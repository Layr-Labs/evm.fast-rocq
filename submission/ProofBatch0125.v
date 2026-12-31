From Candidate Require Import ProofBatch0081 ProofBatch0100 ProofBatch0096 ProofBatch0006 ProofBatch0075 ProofBatch0014 ProofBatch0002 ProofBatch0058 ProofBatch0121 ProofBatch0066 ProofBatch0039 ProofBatch0007 ProofBatch0124 ProofBatch0123 ProofBatch0082 ProofBatch0000 ProofBatch0122 ProofBatch0062 ProofBatch0044 ProofBatch0003 ProofBatch0092 ProofBatch0080 ProofBatch0090 ProofBatch0054 ProofBatch0018 ProofBatch0023 ProofBatch0021 ProofBatch0035 ProofBatch0120 ProofBatch0004 ProofBatch0077 ProofBatch0013 ProofBatch0057 ProofBatch0111 ProofBatch0009 ProofBatch0067 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0089 ProofBatch0045 ProofBatch0046 ProofBatch0024 ProofBatch0025 ProofBatch0032 ProofBatch0040 ProofBatch0056 ProofBatch0073 ProofBatch0043 ProofBatch0047 ProofBatch0010 ProofBatch0011 ProofBatch0055 ProofBatch0070 ProofBatch0063 ProofBatch0095 ProofBatch0083 ProofBatch0097 ProofBatch0103 ProofBatch0085 ProofBatch0086 ProofBatch0034 ProofBatch0098 ProofBatch0091 ProofBatch0012 ProofBatch0084 ProofBatch0051 ProofBatch0093 ProofBatch0076 ProofBatch0094 ProofBatch0060 ProofBatch0072 ProofBatch0059 ProofBatch0078 ProofBatch0114 ProofBatch0074 ProofBatch0064 ProofBatch0118 ProofBatch0020 ProofBatch0029 ProofBatch0068 ProofBatch0088 ProofBatch0052 ProofBatch0053 ProofBatch0065 ProofBatch0119 ProofBatch0019 ProofBatch0026 ProofBatch0108 ProofBatch0101 ProofBatch0116 ProofBatch0104 ProofBatch0087 ProofBatch0106 ProofBatch0028 ProofBatch0071 ProofBatch0105 ProofBatch0069 ProofBatch0038 ProofBatch0079 ProofBatch0041 ProofBatch0117 ProofBatch0061 ProofBatch0005 ProofBatch0037 ProofBatch0113 ProofBatch0049.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Lia.
Module QcRd.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX2 QdU QbYe QZ Qd5 Qla QaF Qaa QbI Qqe QbF Qai QJ Qab QcRD QcRa QcRc QtP QcR2 QeK QN QG Qri QdS QkR Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKk root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yad a ev ->YfS a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec) ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->Y97 op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(YiKf root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiKj input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move&Above).
destruct Live as(_&Cells&_&_&Pass).
destruct(YiK0 a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)as((Heap& (lbl&Place&Slot)) &Keep).
refine(conj(conj _(ex_intro _ lbl _))_).
- destruct Chain as(owns&R&Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own&Floor).
rewrite(proj2(Move owns(proj1(Pass owns R)))b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->Yj last ev i=Yj z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YDI;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
intros q Own High.
destruct(Y8s a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls&_).
rewrite(Above q(proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End QcRd.
Module QcRe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QiK QsC Qg8 Qe5 QdU Qb3 QcM QcOU Qd5 Qcq QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI Qbr QaR QaI QbF QjO Qji Qai QaA Qb9 QJ Qab QcRd QcR2 QjP Qd7 Qk0 QqM Qjp Qj1 QeK QY Qls QaQ QN QG Qap QdY QlX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiKl(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Live x ->Aux x ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a b ->List.In(w2n b)YfP ->(w2n b=240 \/w2n b=245) ->Y7 a ->forall ev rec tail root stack l,YaI x ev rec tail ->xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Y97(w2n b)Yz a a ev rec tail.
Lemma YiKm input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Ym4 start lower ->YAV start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->YiKl start head lower bs tx msg fence first Live(fun x=>You bs tx msg fence first x/\Ypo head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yed x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail C Keys Saved).
- refine(YuT head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuU head bs msg x ev rec tail Targets C Missing). }
pose proof(YfD bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiKk root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder(w2n op)D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiD5 input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq))).
- rewrite !Ybs;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YyA a bs tx h msg fence first owns c floor r t(Ya3 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybs|exact Ra].
Qed.
End QcRe.
Module QcRf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe5 QcM Qd5 QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI Qbr QaR QbF QjO QaA Qb9 QJ QcR2 QeK QN QG Qap Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiKn(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Live x ->Aux x ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a b ->List.In(w2n b)YfP ->(w2n b=241 \/w2n b=242) ->Y7 a ->forall ev rec tail root stack l,YaI x ev rec tail ->xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Y97(w2n b)Yz a a ev rec tail.
End QcRf.
Module QcRg.
Import Qbm QKa.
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
Import HostMemory.
Import QZ QT QbZ QaF Qao Qcd QcNQ QfE QbI Qah QaU Qqf QQ QbO QjG Qbd Qac Qai Qaq QJ QbD Qab Qaj QcPJ QcOK QcPB QaS QlC QeK QlS QY QaQ QN Qar QG QdY Qas Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiKo input ctxt s0 k lower(a u h y:S)f ev rec result bs tx msg fence first owns(q:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached Yz a(Yh f)h ->Yl h=Yl a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->YZ a bs tx msg fence first owns ->w2n bs<=w2n q ->YaK(w2n q+8)(globals a) -> (forall pre rr,evaluate(Ydz(Yh f),h)=(rr,pre) ->YaZ rr ->launch_cell h ev rec q 0 pre) ->evaluate(Yh f,h)=(result,y) ->Yah result ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:YSL ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp&_&Bound&Hi).
change(w2n Yy)with scratchStart in Hi;lia. }
enough(Keep:Yj y q 0=Yj h q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(YiF8 q 0 start h y f ev rec result Kind(proj1 M) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(Yey a h ev rec MG Ex) (Yed a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(reached_trans _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiEp q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Eval))Eval))as(child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner))))bs tx msg fence first owns R q Floor Alloc).
Qed.
Lemma YiKp input ctxt s0 k lower(a u:S)op ev rec tail bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->let body:=Yh(Yax op)in(forall h,reached Yz a body h ->Yl h=Yl a ->forall site name args,Ydx Yic name=true ->name<>strlit "extend_memory" ->YN site name args ->YcQ(Ydz body)h(rjbL h ev rec)site name args) -> (forall h,reached Yz a body h ->Yl h=Yl a ->forall pre rr,evaluate(Ydz body,h)=(rr,pre) ->YaZ rr ->YlM a pre bs tx msg fence first(fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\YeP a p b len)) ->forall h y r,reached Yz a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeP a p b len ->forall q,YA b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena(owns&R&Chain)body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Through:YaK(w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(YiKo input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia)Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx a)as MG.
split.
+refine(Yfwl start h pre h _ ev rec rr Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(Bank h Hit Eq)_ Pre FlowP).
refine(conj(conj(Yey a h ev rec MG Ex)(fun _ _=>eq_refl)) (conj(Yed a h ev MG Pb)_)).
unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own(ex_intro _ p(ex_intro _ z(conj InP Seg)))Floor InQ).
- destruct Flow as[(v& ->)|(err& ->)];[exact Logic.I|reflexivity].
Qed.
End QcRg.
Module QcRh.
Import QaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDS Qoo QcLX QaF Qao Qbp Qah Q2F QNl Qqf QsJ QQ Qac Qai QcLY Qaq QJ QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiKq input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3B(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3E input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi44 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi47 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi38 en z ex C Body).
Qed.
End QcRh.
Module QcRi.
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
Import QN9 QaD QZ QT QU QCV Qcq Qao QaU Qkt Qtp QsJ QQ Qbd Qac Qbn Qaq QJ Qab Qbv Qbl QN Qau Qc2 QiN Qae Qak QcI Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiKr {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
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
assert(Men:mapped en)by exact M.
pose proof(YeWS en fin hp r addr(n2w 1)rv(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiKs {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yp9 o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiKr(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcRi.
Module QcRj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb1 QT Qp0 QkW Q3j QLX QbZ QaF Qao Qcd QAE QaU QS7 Qqe Qqf QsJ QQ QbO QjG Qai Qaq QJ Qab Qaj QcRh QcRi QlC QY QaL QN QG QBB QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiKt input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt r z,reached(Ydz(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Ydz(Yh f0))e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi6J a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(Yg9I input ctxt s0 k lower a u e x0 ev rec YgO _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiKs _ e x0 ev rec site args M Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(YiKq input ctxt s0 k lower a u e x0 ev rec YgO _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6G input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ YgO _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcRj.
Module QcRk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt QC9 QbYa QT QkW Qao Qcd QbI QaU QfJ Qbm QQ QjG Qac Qaq QJ Qab Qaj Q8r QlC QN QG QdY Qas QcR7 QKa Qc1w Qc1z Qbbt QLm QQh Qbmx Qa6 QbZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKu(start s h pre:S)f0 ev rec r bs tx msg fence first sel: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->let Layout:=fun y=>YlM s y bs tx msg fence first sel in(forall site name args,Ydx Yic name=true ->name<>strlit "extend_memory" ->YN site name args ->forall x p ls rt out z,reached(Ydz(Yh f0))h site x ->YTa s ev rec(ev+n2w 112)%w x ->Layout x ->QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yah out ->YTa s ev rec(ev+n2w 112)%w z/\Layout z) ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaH in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qlt.Yfk s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa6.Ydy in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypk x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(YiN s x z _ _ _ _ _ sel Lx(YhNz x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgQJ s ev ev ev ev ev ev rec a Fr Gap Cls Hand Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YTa s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgZ YgO _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiJn start x z s site' ev rec args p ls rt out a(proj1 M)Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YiN s x z _ _ _ _ _ sel Lx(YhO4 sel start x z ev rec site' args p ls rt out bs tx msg fence first(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell)) (Yph s h _ _ _ _ _ sel Eq)) (conj(Yed s h ev MG Buf)Ah)).
Qed.
End QcRk.
Module QcRl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr Qat QT QU QbI3 Qan Qah Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc20 Qc21 QKa QbYV QRR QSv Qc22.
Theorem YiKv sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YlM ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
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
pose proof(YhO5 sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(YiN ex en z _ _ _ _ _ sel(Yph ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y5T ex last1 ef bs tx msg fence first sel Ft1).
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
pose proof(YhO6 sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(YiN ex en2 z2 _ _ _ _ _ sel(Y5T ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y5T ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Y5T ex u2 last2 bs tx msg fence first sel Final(Y5T ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End QcRl.
Module Q4R.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Q0e Qat QT QU QDS Qan Qao Qah Qgy QS7 Qtp Q1l Q2F Qqf QEZ QQ QbO Qa9 Qac Qai QJ Qeq QgS QY QaL QN QG QcRl QKa Qc1z Qc1w QLm QxN QtX Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Theorem YiKw sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yjn)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yjn,ex)=(Some(panSem.Return v),ef) ->YlM ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
refine(proj2(Y31 ex ef v(fun y=>rjbL o ev rec y/\YlM ex y bs tx msg fence first sel)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(YiN ex x y _ _ _ _ _ sel Fx(YhNz x y _ _ _ _ _ sel(refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi39 x y o ev rec Fe Gap Step Bx)|].
exact(YiN ex x y _ _ _ _ _ sel Fx(YhO3 sel x y bs tx msg fence first Step)). }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjn ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi35 input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yp9 o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ refine(YiN ex en z _ _ _ _ _ sel(Yph ex en _ _ _ _ _ sel eq_refl)_).
exact(YiKv sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (YjB ex en _ _ eq_refl Cache) (YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(Yg9H input ctxt s0 k lower en z ec _ D U P Re Yi36 Yi37 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Q4R.
Module QcRm.
Import QaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDS Qoo QaF Qao Qbp Qah Q2F QNl Qqf QsJ QQ Qac Qai QcLY Qaq QJ QY QN QG Qak QOQ QKa QcRl Q4R Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiKx sel input ctxt s0 k lower(a u e o:S)ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YlM x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target&Floor&Order& (RM&Cache&Idx) &Addr&Key).
refine(YiN x en z _ _ _ _ _ sel(Yph x en _ _ _ _ _ _ eq_refl)_).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiKv sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiKw sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi38 en z ex C Body).
Qed.
End QcRm.
Module QcRn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd7 Qat Qp0 QU Q0t Q59 QDS Qbc QLX Qao Qbo QQ Qac Q3T Q8v QJ Qab Qaj Qbv Qae0 QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Key.
Context(ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>Yga t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses(Fr:YH ev)(Root:YH root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma YiKy(g x:S)val:LiveAt g ->mapped g ->YdEt g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YU1 g delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YxS x(Y8(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YU1 in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)]; [injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).
destruct(YdEv g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_&K&Loc).
exists key;split;[|exact K];unfold Ya;rewrite Loc;exact Word.
Qed.
Lemma YiKz suffix(mid x:S)val:LiveAt mid ->Yga4 suffix=true ->suffix<>delegated_warm ->mapped mid ->YdEt mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price suffix)mid delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YxS x(Y8(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(YiKy g x val(YoT mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)M(YWZ mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaT.
- match goal with Run:evaluate(YU1,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Yga5 _ _ _ _ Checked Mu R eq_refl)as(Bad&_).
exact(False_rect _(Ne(eq_sym Bad))).
Qed.
End Key.
Lemma YiL0 suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:Yga4 suffix=true ->suffix<>delegated_warm ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in Ysf main start P ->reached main start(price_and_warm name suffix)s ->P s ->reached(price_and_warm name suffix)s delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YxS x(Y8(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Yga5 _ _ _ _(proj1(Yga6 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(Yjn,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YoT x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdEu en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(YdEn en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Post;refine(YiKz ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv(Same z mid eq_refl Post)Checked Ne(YI _ _ _ _ Call Ms)(YWZ z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRn.
Module QcRo.
Import QIk Qbd7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc23 QKa Qbd5 QTq QbYt QbS8 Qb1 QT Qp0 QcLr Q0t QLX QcLs QbZ QaF Qao QaU QsJ QQ QjG QF0 QbS7 Qac QbFf Qaq QJ Qab QcRn QlC QaL QN QCE Qak QBB QLi QbS6 QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiL1 sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->forall site x args p ls rt,reached(Ydz(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->YlM x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi4w op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGe(set_locals ls(dec_clock x))ev).
{ destruct(wmark(Yhs op)site)eqn:Mk.
- apply Yg9N in Mk;subst site;destruct Here as(_& <-).
apply(Y8D x ev ls Fe(proj1 Px));exact(Y8X x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgR1 op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgZy price_site price_leaf Y30 price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site YfZ9 price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiL0(YdF1 op)_ z mid x(Yhs op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(Yga6 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y8X x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(YiN x en t _ _ _ _ _ sel(Yph x en _ _ _ _ _ sel eq_refl) (YhO8 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx(YoT x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcRo.
Module QcRp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QKa Qb1 QZ QT QkW Q3j QbZ QaF Qaa Qao QAE QfE QbI Qah QcMB Qbm Qqe Qqf QQ QbO Qac Qai QJ Qab Qaj QcRj QcRk QcRm QcRo QlC QY QaL QN QG QBB QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiL2 sel input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall pre r,evaluate(Ydz(Yh(Yax op)),h)=(r,pre) ->YaZ r ->YlM a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YgC op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiKu start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKt input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(YiN a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiL1 sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor&Order&Ind&Handles).
pose proof(YKG f W Ne Nw)as Ty.
refine(YiKx sel input ctxt s0 k lower a u h x ev rec YgO _ site f args bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
rewrite<-Lf in AtY,Root,Cbk.
refine(YTT input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite<-Lf in Hit.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Hit AtY Here)as(q' &Reach&_).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcRp.
Module QcRq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb1 QZ QT QbZ QaF Qaa Qao QfE QbI Qah QcMB Qbm Qqe Qqf QQ Qac Qai QJ Qab Q8r QcRj QcR7 QlC QY QaL QN QG QBB QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiL3 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->forall pre r,evaluate(Ydz(Yh(Yax op)),h)=(r,pre) ->YaZ r ->YPD a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YgC op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiJo start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _(_&_&Above&_)_ C site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as<-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKt input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End QcRq.
Module QcRr.
Import QcRp Qhr Qji QgS QcRg QcRq QeK Q8r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsC BBCopy Qe5 QcM Qd5 QaF Qcn FrameIterationWork Qa5 QbU Qam QbI QSl Qbr QaR QaI QbF QjO Qai QaA Qb9 QJ QcR2 QcR3 QN QG Qap QdY QlX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiL4(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Live x ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a b ->List.In(w2n b)YfP ->(w2n b=244 \/w2n b=250) ->Y7 a ->forall ev rec tail root stack l,xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Y97(w2n b)Yz a a ev rec tail.
Lemma YiL5 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->YmJ bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\Yme(dec_clock x)) ->YiL4 start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yed x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW&Core).
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiJe tail input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(YiJh input ctxt s0 k lower a u(w2n op)ev rec root stack tail l D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(YiL3 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(YiKp input ctxt s0 k lower a u(w2n op)ev rec tail bs tx msg fence first D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers(YiL2 _ input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End QcRr.
Module QcRs.
Import QoX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb BBCopy Qe5 QcM Qaw QbZ QaF Qcn FrameIterationWork Qa5 Q5P QbU Qam QbR QbI Qah Qkt QqA Qbr QaR QQ QaI QbF QjO Qai QaA Qb9 Qaf Qaq QJ QpE Qq1 Qd7 QY QN QG Qap QrG Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiL6(start head:state 64 HostMemory.HostMemory)lower:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a b ->List.In(w2n b)YfP ->List.In(w2n b)YoZ ->Y7 a ->forall ev rec tail root stack,YaI x ev rec tail ->YaB x ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->YbX start y/\(qbb a ev rec u \/YWx start a a u ev rec tail lower).
Lemma YiL7 input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->YiBT start lower ->Yg98 start lower/\payment_rejected start lower ->YiL6 start head lower.
Proof.
intros D start U P At Launch(Disp&Reject)x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(YCu(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(YiEm a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec(Yey x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yem(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
rewrite<-Q in I;cbn in I;do 6(destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yey x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|now right].
Qed.
End QcRs.
Module QcRt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QnD Qlt QbYm QbWc QbRv Qgi Qhv Qd5 Qnn Qaa Qao QbR QaG Qkt QqA QbF Qwk Qh3 QAk Qab QcKa Q6n Qov QlL QJx QN Qa3 QiA Qru.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiL8(start s t:S)lower ev rec tail root stack(Q:word 64->N->Prop):YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->YuH s ->YOs s Q -> (qbb s ev rec t \/YWx start s s t ev rec tail lower) -> (forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YE t ev ->~YIx t) ->YuH t/\YOs t Q.
Proof.
intros C N(Act&Full&_)Old Seg Route Cells Fresh.
assert(Obs:Yd9 s t ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
destruct(YaM _ _ _ N)as(((Low&Roof&Room) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:YH ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len).
{ intros p r[Pair|I].
- injection Pair as<- <-;exact(YgQl s t ev rec Fr Act Cells).
- destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y3U s t ev p r High Fp Above(Full p r I)). }
assert(Prior:packet_order t((ev,rec)::tail)).
{ refine(Yi1F s t _(Old ev rec tail C)_ Back).
intros p r[Pair|I].
- injection Pair as<- <-.
exact(Yi1I s(set_globals(globals s)t)ev rec(proj1 C)(proj1 C)Fr Act Cells).
- destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fp).
exact(Yi1G s t ev p r High Fp Above(Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,YaI t e top rest ->packet_order t((e,top)::rest) /\ forall p r,List.In(p,r)((e,top)::rest) ->forall b len,YcK t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest(E&R&Chain).
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&_&child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
exact(conj Prior P).
- assert(Diff:~YE t ev).
{ unfold YE in*;intro A;rewrite Et in A;injection A as<-;lia. }
assert(Empty:forall b len,~YcK t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
+split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+intros p r[Pair|I];[injection Pair as<- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.
Lemma YiL9(start x a u y:S)lower root stack ev rec tail l bs tx msg fence first:Yl a=Yl x ->Yl y=Yl u ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->Yfk a u bs tx msg fence first -> (qbb a ev rec u \/YWx start a a u ev rec tail lower) -> (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p) -> (~YE u ev ->~YIx u) ->Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Proof.
intros Begin End Chain Nest(_&Pack&_)Floor Own Order Move Route Cells Fresh.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YOs a Q ->YuH u/\YOs u Q).
{ intros Q Old;exact(YiL8 start a u lower ev rec tail root stack Q C Nest Pack(YEW x a Begin Order)Old Route Cells Fresh). }
destruct(Carry(Yi1J msg)(Yzm x a msg Begin Floor))as(O&F).
split;[exact(Yzm u y msg End F)|].
split;[|exact(YEW u y End O)].
exact(YBY u y bs tx msg fence first End(Yi1S a u bs tx msg fence first(YBY x a bs tx msg fence first Begin Own)Move(fun Q Old=>proj2(Carry Q Old)))).
Qed.
End QcRt.
Module QcRu.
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
Import QaC Qbk Qde Qey Qbh Qbi QaL QnA QaQ Qae QbA Qa0 Qad.
Open Scope N_scope.
Import alignment.
  Definition YiLA(owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=owns b len \/(w2n hp<=w2n b/\24<=len/\w2n b+len<=w2n stop).
Theorem YiLB {F}(s t:state 64 F)bs tx msg fence first hp stop owns:YZ s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first(YiLA owns hp stop).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- assert(Post:Ydc t stop owns((old++fresh)++warm)).
{ apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready&Apart).
split;[exact Ready|].
intros b len c k[Before|(Low&_)]Seg.
++exact(Apart b len c k Before Seg).
++right;pose proof(YRL s hp r c k(proj1(proj1 Gr r I))Seg);lia.
-- split;[exact Unique|intros b len[O|Fresh]].
++specialize(Bounds b len O);lia.
++lia.
Qed.
End QcRu.
Module QcRv.
Import QaQ Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy QbSq QbSt Qrp QbdO Qb3 QJN QZ Qgi Qd5 Qcq QaF QbR QbI QQ QbF Qac Qh3 QCZ QJ Qab Qaj QcRu QcKa Q6n QlL QJx QeK QlS QN QG Qae Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLC(a u:S)ev rec tail l hp stop root stack(Q:word 64->N->Prop):YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yd9 a u ev rec ->Yn u stop ->Ygb7 a u ev rec tail l hp ->Yj a l 16<>panSem.Word(n2w 1) ->YOs a Q ->YOs u(YiLA Q hp stop).
Proof.
intros C N(_& (_&Tl&_) &_&L)Obs Ptr((St&_&_&Slot) &Back&top&Top&Origin)Big Old.
unfold Yn in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
refine(Yi1K a u ev rec tail root stack _ C N Tl _(proj1 St)Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len[Del|(l0&c&S0&D&Cap&Small&Low& ->)].
+left;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&Span&_& [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists l,c;auto 8.
Qed.
Lemma YiLD(en u:S)root stack ev rec tail l hp bs tx msg fence first owns:YaI en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YuH en ->YOs en owns ->YZ en bs tx msg fence first owns ->Yn en hp ->Yd9 en u ev rec ->Ygb7 en u ev rec tail l hp ->YuH u.
Proof.
intros C N(_& (_&Tl&_) &_&L)Order Prefix(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Ptr Obs((St&_&_&Slot) &Back&top&Top&Origin).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yi1H en u ev rec tail root stack C N Tl Order(proj1 St)Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d L D0 C0)|lia].
- intros b len[Del|(q&c&S0&D&Cap&Small&Low& ->)].
+exact(or_introl(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&_)].
*left;right;exists l,c;auto 8.
*right;intros p r I a n W.
pose proof(Bounds a n(Prefix ev rec tail C p r(or_intror I)a n W))as B;lia.
Qed.
Theorem YiLE(start en u:S)root stack ev rec tail l op bs tx msg fence first:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YaI en ev rec tail ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->Y7 en ->Yem en ->Ykp en bs tx msg fence first ev ->YVp en ev tail ->Yj en l 16<>panSem.Word(n2w 1) ->Ys2 en msg ->YsS en bs tx msg fence first ->YuH en ->evaluate(Yz,en)=(None,u) ->xinv ev rec tail l u/\Yd9 en u ev rec/\Ys2 u msg/\YsS u bs tx msg fence first/\YuH u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor(owns&Rt&Prefix)Order Call.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_&_&_&MF&FH&_).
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
pose proof(YgCd en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(Y7R start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Top&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
destruct(YgCM start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_&Obs) &_).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(YiLC en u ev rec tail l hp stop root stack(Yi1J msg)Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(YiLD en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(YiLA owns hp stop);split.
+apply(YiLB en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+exact(YiLC en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.
Theorem YiLF(start x a u y:S)root stack ev rec tail l bs tx msg fence first(op:word 8):mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)YnS ->eval a Yar=Some(ValWord(w2w op)) ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->xinv ev rec tail l a ->Yad x ev ->Y7 x ->Yem a ->evaluate(Yz,a)=(None,u) ->Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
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
split.
- refine(Yi2n start x y ev rec tail l Full Chain Time _(Ygw u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(Yzm u y msg End NewFloor)(conj(YBY u y bs tx msg fence first End NewOwner)(YEW u y End Ou))).
Qed.
End QcRv.
Module QcRw.
Import Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt QbYm Qgi Qd5 QbR QbF Qwk Qh3 QCZ Qab Qaj QcKa Q6n QlL QJx QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiLG(start x a u y:S)root stack ev rec tail l bs tx msg fence first:Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YaI x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->xinv ev rec tail l a ->xinv ev rec tail l u ->Yd9 a u ev rec ->Yfk a u bs tx msg fence first -> (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YOs a Q ->YOs u Q).
{ intros Q Old.
destruct(YaM _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
refine(Yi1K a u ev rec tail root stack Q C Nest Tl Old(proj1(proj1 Xu))Obs _).
intros b len Item;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(YgQl a u ev rec Fe Act Keep b len Item)). }
split.
- refine(Yi2n start x y ev rec tail l Full Chain Time _(Ygw u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+exact(Yzm u y msg End(Carry(Yi1J msg) (Yzm x a msg Begin Floor))).
+split.
*exact(YBY u y bs tx msg fence first End(Yi1S a u bs tx msg fence first(YBY x a bs tx msg fence first Begin Own)Move Carry)).
*refine(YEW u y End _).
destruct(YaM _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
exact(Yi1H a u ev rec tail root stack C Nest Tl(YEW x a Begin Order) (proj1(proj1 Xu))Obs(Yi1I a u ev rec(proj1 C)(proj1(proj1(proj1 Xu)))Fe Act Keep) (fun b len Item=>or_introl(YgQl a u ev rec Fe Act Keep b len Item))).
Qed.
End QcRw.
Module Qpg.
Import QjP Qan Qhr Qay Qat QcR0 Qdw Qcu QcRe QcRf QcRg QeK Q3U Qb3 Q8r QcRr QcR2 Qh3 Q7N QcR1 Qac QcRs QcRt QbWc Qov QcRv QQ Qas QjO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qlt QgG Qe5 Qg6 QJN QcM Qgi Qd5 QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI Qbr QaR QaI QbF Qwk QCZ QaA Qb9 QJ Qab QhE Q6n QcRw QlL QJx Q3U QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiLH {F}(head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop):=forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->Live x ->live_history Live head x ->forall a u(op:word 8),Yl a=Yl x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->List.In(w2n op)YfP ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfk a u bs tx msg fence first/\ ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a).
  Import ListNotations.
Definition YiLI(v:N):=List.In v[49;59;60;63;71;84;85;93].
  Definition YiLJ {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop) (Covered:N->Prop):=forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a u(op:word 8),Yl a=Yl x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfk a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a) ->forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaI x ev rec tail ->Yv6 start x bs tx msg fence first ->xinv ev rec tail l a ->Yad x ev ->Covered(w2n op) ->xinv ev rec tail l u/\Yd9 a u ev rec/\ (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Definition YiLK {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop)pl rows n bo arr log buf:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->Yv6 start x bs tx msg fence first -> (forall ev rec tail,YaI x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykp x bs tx msg fence first p) ->YbE(dec_clock x)y j ->YiJV x y bs pl rows n bo arr tx log buf msg fence first.
Definition YiLL {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->Yv6 start x bs tx msg fence first -> (forall ev rec tail,YaI x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykp x bs tx msg fence first p) ->Aux x -> (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~(((Yk0 op \/w2n op=64) \/w2n op=92) \/Ym8 a(w2n op)) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->reached driver head Yz a ->lower<=clock u -> ~YbE(dec_clock x)y j ->y=Ykr(dec_clock x)u pc -> ~Ye5 a op ->List.In(w2n op)YfP ->Yfk a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a) ->forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaI x ev rec tail ->xinv ev rec tail l a ->Yad x ev ->YuH x ->(w2n op=85 ->xinv ev rec tail l u/\Yd9 a u ev rec/\ (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\ (w2n op=255 ->Yvh start y/\Ys2 y msg/\YsS y bs tx msg fence first/\YuH y)).
Lemma YiLM v:List.In v YfP ->~YiLI v -> ~List.In v YnS ->v<>255 ->List.In v YoZ.
Proof.
intros I Fixed Logs Last.
do 8(destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold YiLI;cbn;auto 10|]).
do 5(destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6(destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _(Last(eq_sym Eq))).
Qed.
Theorem YiLN(start head:S)lower bs tx msg fence first(Live Aux:S->Prop)Covered pl rows n bo arr log buf floor: (forall x,Aux x ->You bs tx msg fence first x) ->YiJR start head lower bs tx msg fence first ->YiL6 start head lower ->YiL4 start head lower bs tx msg fence first Live ->YiKn start head lower bs tx msg fence first Live Aux ->YiKl start head lower bs tx msg fence first Live Aux ->YiLJ start head lower bs tx msg fence first(fun x=>(Live x/\live_history Live head x) /\Aux x)Covered ->YiLH head lower bs tx msg fence first Live ->YiLK start head lower bs tx msg fence first Live pl rows n bo arr log buf ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x) -> (forall x,Live x ->Yaw x) -> (forall x,Qbr.driver_prefix head x ->mapped x) -> (forall x,Qbr.driver_prefix head x ->YbC x log) ->mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs -> (forall x,Qbr.driver_prefix head x ->lower<=clock x ->Y7 x) -> (forall v,YiLI v ->Covered v \/v=85) ->YiLL start head lower bs tx msg fence first Live Aux ->Yi2r start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(Yho start x bs tx msg fence first Full Floor Own)as(Res&Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order(YiJW start x y j bs pl rows n bo arr tx log buf msg fence first floor M BaseStart SpongeStart(Jx x Past) (MapHead x Past)Bank Full Own Floor(Warm x Past On ltac:(lia)Lx)Addr(Links x Lx)Geo Run Next Done(Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qb8.Ye8 x On)as(_&_&_&Positive).
destruct(Pass x Past On ltac:(lia)Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move&Copy).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Ygw x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write&Destruct).
destruct(classic(YiLI(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec(w2n op)255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)YnS))as[IsLog|Skip].
2:{ pose proof(YiLM _ I OtherByte Skip Other255)as Byte.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaI a ev rec tail)by exact(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill))).
assert(Handlers:Y97(w2n op)Yz a a ev rec tail).
{
assert(Chain:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya3 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind(Arena x Past ltac:(lia))ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[YoZ List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiJc(w2n op)Yz a a u ev rec tail l bs tx msg fence first Ca Xa(YBY x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte(Arena x Past ltac:(lia))ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiJa start a u ev rec tail lower(YI _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
pose proof(YiL9 start x a u y lower root stack ev rec tail l bs tx msg fence first eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(YiJZ start x u lower root stack ev rec tail pc bs tx msg fence first(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia))Call C Nest Res Move Route By(proj2(proj2 Post))Cells Fresh Sites). }
exact(YiLF start x a u y root stack ev rec tail l bs tx msg fence first op M Site IsLog Fetch eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Buf(Arena x Past ltac:(lia)) (Copy(or_intror IsLog))Call). }
assert(Ready:xinv ev rec tail l u/\Yd9 a u ev rec/\ (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj(conj Lx H)Evidence)a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu&Obs&Keep).
exact(YiLG start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End Qpg.
Module QcRx.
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
Import list.
Import Qbf QbVR QbIR Qih QBu QfK QZ QT Q7s Qfb Qww Qaa Qao QaH Qcd QFv QbO4 Qhq QaU QfJ QqW QV6 Qbm QpX QbO3 Qkt Qtp QcK7 QAF QQ QbO QfH Qac Q5f QdH Qaq QJ Qaj QfU QN SiteTracker QkI Qay Qbx QcK6 Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YiLO(ev p:word 64):=forall i,List.In i[64;72;96;192] ->p<>(ev+n2w i)%w.
Definition store_scratch {F}(s:state 64 F)ev rec l(x:state 64 F):=qbb s ev rec x/\placeP x ev rec l/\ forall p,YmL ev rec p ->w2n rec<=w2n p ->YiLO ev p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).
Lemma YiLP {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->qbb s ev rec z -> (forall p,w2n rec<=w2n p ->YiLO ev p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap(_& (_&Bank&Handle) &Cells)Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i[8;88;232] ->Yj z ev i=Yj x ev i).
{ intros i K;unfold Yj;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal(@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_&Away&Eq).
split;[exact St|split].
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+exact(eq_trans(Keep p Hi Clear)Eq).
Qed.
Lemma YiLQ {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x -> (forall k,List.In k QFv.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall p,w2n rec<=w2n p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(YiLP s x z ev rec l Fr Gap X(YDn s x z ev rec Fr Gap Keys Words(proj1(proj1 X))(proj2(proj1 X))) (fun p H _=>Words p H)).
Qed.
Lemma YiLR {F}(s t o:state 64 F)ev rec stmt r writers l:Yjs refund96(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s(store_scratch o ev rec l)site f args) ->store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->YaZ r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y Eq(B&Pl&Cells).
split;[exact(Yp9 o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq(Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YFM(YGn writers)f=true ->YN site f args ->YhQ stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Yt8;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YGn in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Yt8;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YXn stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl&Cells).
split;[exact(Y5Y stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(YDv stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At(Cells p Cl Hi Clear Init)En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Yt8;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiLP o x z ev rec l Fr Gap(conj Ix Ptr) (YfxE stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YHw(set_locals ls(dec_clock x))z ev _ YbO0 r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Yt8;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiLP o x z ev rec l Fr Gap(conj Ix Ptr) (Yfx0 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.YfXL Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YHw(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(Yet5 stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(YiLP o x z ev rec l Fr Gap Ix(proj1(YhzN x z o ev rec _ _ r0(ev+n2w 112)%w(or_introl eq_refl)Sp Fr Gap(proj1 Ix)Body Fl))_).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_=>pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiLS {F}(s h t:state 64 F)ev rec kb bs lower r l:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YhzS s h ev rec lower ->store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YiLR h t s ev rec _ r YhzK l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzK in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxa guestFn_op_sstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YiLQ s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
pose proof(All _ _(Yaa _ _ _ _ At))as K.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(YiLQ s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgIy)by(unfold YgIy;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
exact(YiLQ s x z ev rec l Fr Gap(conj W Ptr)G Words).
Qed.
End QcRx.
Module QcRy.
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
Import Qlt QbYc Qc81 QUt QT Qja QCD Qgi Qfb Qd5 QaF Qaa Qao QfI QbI Qah QyX QyM QaU QfJ Qtp QcK7 QdI QQ QbO QbF Qwk Qac Qai QJ Qab Qaj QcKE QcKS QcQ0 QcKC QcKD QcRx QTt QeK QlS QY QN Qar QG Qay Qbx QoW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiLT input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YxL lower s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfk s t bs tx msg fence first ->Yhzm start lower s ev rec msg -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeP s p base len ->forall watch,YA base len watch ->Yhzs s lower ev rec msg watch) ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhze input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
assert(Handler:forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
refine(YiLS s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YhE s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
destruct(YhzR s t ev rec Fetch Ms Fr Gap St Buf(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow))Run)as((_&Obs) &_).
pose proof(Yi0p s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow)))Run)as Post.
assert(Keep:forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YFq s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
assert(Safe:YiLO ev addr).
{ intros i I Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(Yzx s ev rec hp addr(Yfg s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(YhyZ Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeP s p base len ->forall addr,YA base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(YiH8 input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(Yhzp input ctxt s0 k lower s ev rec msg addr D Site U P _(Yhzt start s lower ev rec msg addr Tables(Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(YhXW s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcRy.
Module QcRz.
Import QFt QjQ QcK3 Qau.
Import QT SiteTracker.
Import QcKF QcQ1 QcQ3 Qov Qrp QsC Qji QlX Qh3 Qhr Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qb3 QaF Qa5 QbR QaG QbI Qah Qbr QaR QQ QaI QbF Qac Qai QJ Qab QcKN QjP QhE Qqg Qd7 QcKi Qpg QcRy QcKE Qk0 QcKk QqM Qjp Qj1 QcPx QcL0 QeK QlS QaQ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLU input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Yrk start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->YiHA start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder ->let Aux:=fun x=>You bs tx msg fence first x/\Ypo head bs msg x in YiLL start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs(Keys&Targets)pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx(fun _=>Ly))as Hy.
assert(Test:YiH1 a b).
{ split;[split;[exact No|unfold Yi0W;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next(conj Lx H)(conj Ly Hy)Cut W Bank Keys Targets pc u b(conj NC(conj Pc EndFull))Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(YCu(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YuT head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuU head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e&r&aa&ak&_&_&_&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
assert(Eq:Yl a=Yl x)by reflexivity.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region&Rt&All).
exists region;split;[exact(Ya3 x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(YeP(Yl x)p base len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yar=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof Tables as(hp&_&_&_&Ptr&_).
assert(Ca:YaI a ev rec tail).
{ destruct Chain as(Ev&Cur&Ch);exact(conj Ev(conj Cur(YhJ x a ev rec _ eq_refl Ch))). }
destruct(YiHL input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp D U P Site Fa Body Bound CallLayout Links(YfD bs tx msg fence first x a ev eq_refl Target)Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C(Ys3 x a bs tx msg fence first ev Eq(Logs ev rec tail Chain ev rec(or_introl eq_refl))) (YEW x a Eq Order))as(Headers&J).
refine(YiHH start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _ Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source&Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi21 input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(YfD bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi2S input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(YfD bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;exact Bound)Source))as Duties.
refine(YiLT input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fa Body X Fr Gap(proj2 L)U P Bound Cells Nest Ba C Move(Yi1r input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound) (path_mapped _ _ _ _ M Site) (Yi20 start lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yhzx a lower ev rec msg watch(Yhzv input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)C Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(YhzC base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(YdZ a bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcW x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfD bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Yi1x input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2R input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound) (path_mapped _ _ _ _ M Site)Jname Source h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcRz.
Module QcS0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QFe Qb3 Qa5 QaG QbI Qbr QaR Qai QJ Qab QeG QcL3 QcKU Qpg QcKT QeK QlS QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLV input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->YmJ bs pl rows n bo arr tx log builder msg fence first a) ->Yi0v start head lower bs pl rows n bo arr tx log builder msg fence first Live ->YiLJ start head lower bs tx msg fence first Live(fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e&r&aa&ak&Fr&_&Gap&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeP(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner&Apart).
destruct(Yi2Y input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D Site(proj2 L)Owner)as(Head&Recipient).
refine(Yi0s input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Time Head Nest Ba C Move _).
refine(Yi0u input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak D Site U P _(proj1 X)Fr(proj2 L)_ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)as(_&ws&item&_&Work&_&_&_&Pre&Sep).
exists ws,item;exact(conj Work(conj Sep(YcT a(Yl a)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QcS0.
Module QcS1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QyS QeR Qbf QtI QbIR QbTD QbIU QbIT QOi QbCE QT QlQ Qfb QbZ FirstDirectRows QJ8 QDr QI6 QaF Qaa Qao QFv QaE QaU QwR QqW QQ Qa9 Qy6 Qbd QfU QaL QN SiteTracker Qay Qt8 Qbx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YiLW {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdL h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YdL h z ev rec.
Proof.
intros Fr Gap(Live&Obs)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
split;[exact(YKD x z ev rec Fr Gap Keys(fun a A=>Words a(N.le_trans _ _ _ Lo A))Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcS x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Theorem YiLX {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->YaB h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YdL h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfHN(Yh guestFn_op_tstore)h(fun x=>YdL h x ev rec) (fun x y H _ _ W=>Ysc h x y ev rec H W)YL8 _ M tstore_checked r t(conj Live(fun _ _=>eq_refl))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At Bank En Body Flow.
exact(YkR _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb2 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(Ysc h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YiLW h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YiLW h x z ev rec Fr Gap W).
+exact(YfgD x z args b ls rt o(Yda _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
Theorem YiLY {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 93)))).
pose proof(Yhd s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 93))=(r,z) ->Yah r ->YdL s z ev rec).
{ intros z r Step Good.
refine(YzH(YaY s(n2w 93))z _ _ _(fun x=>YdL s x ev rec)r tstore_route(Yxk _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(Ysc s x y ev rec Eq B).
- intros y o Body Flow.
exact(YiLX h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o Ms Ready(proj1(proj1 Live))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(Y7v s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End QcS1.
Module QcS2.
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
Import Qlt QbYc Qc81 Qc80 Qja Qgi Qfb QbZ Qd5 QJ8 QDr QI6 QaF Qao QbI Qah QyX QyM QaE QfJ QQ QbF Qbd Qwk Qac QJ QgS Qaj QTt QcS1 QeK QlS QaL QN Qar QG Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Theorem YiLZ input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfk s t bs tx msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeP s p b len ->forall x,YA b len x ->memory t x=memory s x) ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&Hp&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(YhXV s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj(conj St Place)Buf)R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post&_).
destruct(YiLY s t ev rec bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_&Obs).
assert(Keep:forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YFq s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YXh _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycr s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaB h ev rec)by exact(Yey s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(Yhya h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- now left. }
pose proof(YhXW s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcS2.
Module QcS3.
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
Import QaC QhH Qbw Qbf QaD Qb3 QbIS QbFM Qex QT Q70 Qw8 QbI1 Qd8 FirstDirectRows QLG QvH Qww QDr Qao Qnr Qhq QaE QaU QQ Qa9 QfH Qax Qxw QdH QId Qj6 Qaq QJ Qab QcJz QaL QaQ QN Qar Qyv SiteTracker Qay Qbx QaT Qae Qaz QanG Qad.
Import QCA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qj6.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qj6.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qj6.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya3 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeV8 u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeV3 u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(Qyv.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(Yhd u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QLG.YeV5)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QLG.YeV6)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeVA e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeV g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcN u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YBf e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->journal_word e bs tx log msg fence first a ->memory t a=memory e a.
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
assert(Off:w2n(YD bs)+52<=w2n a/\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YA in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(YD bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(Yrg e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:YZ x2 bs tx msg fence first wide).
{ refine(YfeA e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QhH.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(YeSp _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[lia|].
change(w2n h+8*4<dimword 64);rewrite YF0 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:YZ x5 bs tx msg fence first wide).
{ refine(YF7 x2 x5 bs tx msg fence first h(Yac h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yn;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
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
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeVI h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yda _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcS3.
Module QcS4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QbFa QT QCy QDr Qaa Qao Qn5 QQ Qkz Qaq QJ QcJz QjZ QN SiteTracker Qae.
Import QCA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(YtE ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YCD ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply Yew in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yf9 in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeVF x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yf9 in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeVF x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply Yew in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVD x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YmB in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVH x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YmB in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YkS _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfZ1 h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YCD ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End QcS4.
Module QcS5.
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
Import QeR Qbf Qlt QtI QbNk QbIR QbIU QbIT QT Qja Qd3 Qgi Qfb QbZ Qd5 QJ8 QDr QI6 QaF Qao QFv QbI Qah QyX QyM QaE QaU QfJ QqW QQ Qa9 QbF Qy6 Qbd Qwk Qac QJ QgS Qaj QcJz QcS2 QSI QTt QcS3 QcS4 QfU QeK QaL QN Qar SiteTracker QG QkI Qay Qbx Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=w2n rec ->YaB h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->YmL ev rec addr ->cellP h ev rec addr(memory h addr) ->journal_word h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n bs<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YA in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At Current En Body Flow.
exact(YDv _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKD x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YY5 z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKD x z ev rec Fr Gap(YfgD x z args b ls rt o(Yda _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YY5 z ev rec _ _ LowWord Stack(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(Cells:YmL ev rec addr/\Ye3 ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YWl;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YA in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YXh _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycr s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaB h ev rec)by exact(Yey s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem YiLa input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfk s t bs tx msg fence first ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(YiLZ input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p r I b len Dseg)as(O&Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr D Site Fetch Run(proj1 X)Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj(or_introl Floor)Cell))).
Qed.
End QcS5.
Module QcS6.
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
Import QOG QbYc QbT8 QT Qd3 Qgi Qfb Qd5 QaF QbI QaU QfJ QsP QQ QbO QbF Qwk QJ Qab QTt QY QN QJV QkI Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiLb {F} main(start a u:state 64 F)lower root stack ev rec tail l op bs tx msg fence first hp:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yn a hp ->w2n hp<=scratchStart -> (forall h y r,reached main start(Yh(YuK op))h ->reached Yz a(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->lower<=clock y -> (rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\ forall p,Yep a ev p ->scratchStart<=w2n p ->YmL ev rec p ->Ye3 ev rec p ->YNz ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->xinv ev rec tail l u/\Yd9 a u ev rec/\ (forall p,Yep a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS a ev rec(proj1 X))as Floor.
assert(Post:forall h y r,reached Yz a(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r -> (rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\ forall p,Yep a ev p ->scratchStart<=w2n p ->YmL ev rec p ->Ye3 ev rec p ->YNz ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r(reached_trans _ _ _ _ _ _ Site Path)Path Eq Eval Good(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(YgDT Yz a a u root stack ev rec tail l op bs tx msg fence first Byte(reached_root _ _)Fetch M Nest(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good))Run)as((Xu&_&Obs) &_).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(YFq a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C&H&U&L&Cell).
exact(YXh Yz a a u ev rec op p Byte(reached_root _ _)Fetch M Fr Gap Floor H(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell)Run).
Qed.
End QcS6.
Module QcS7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjr QbYq QbT0 Qgi Qfb QWe Qd5 Qan QaF QbI Qah QfJ Q3a QP8 QcNZ QdI QQ Qa9 QbF Qbd Qe8 Qwk Qac Qai QJ Qab Qaj QcS6 QeK QN QJV QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiLc input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YB2)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YiLb _ start s t lower root stack ev rec tail l op bs tx msg fence first hp Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+destruct Kind as[->|[->| ->]].
*exact(Yfdu input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfdt input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfeP input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Light:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
*exact(proj2(proj1(YiAu input ctxt s0 k _ YCb h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Visit Light U V Run Good Ty))).
*exact(proj2(proj1(YiAu input ctxt s0 k _ Qjr.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Visit Light U V Run Good Ty))).
*destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj2(proj1(YiAx input ctxt s0 k _ YBa size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
+destruct Yzw as(Cc&Ka&Kc).
exact(YgQv false input ctxt s0 k _ Ykl YCb h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct Yzw as(Cc&Ka&Kc).
exact(YgQv false input ctxt s0 k _ Ykl Qjr.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgQv true input ctxt s0 k _ YBa size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QcS7.
Module QcS8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbYq QYV QC9 Q8K QbWS QqN QrA QfK QZ QT QmF QbIC Qaa QbI QaU QfJ Qbm QsP QQ QbF Qfd Qac Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Clear:YeN ev rec addr.
Definition copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_inv z.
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
- exact(YPp x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High).
Qed.
Lemma copy_end(x z:state 64 F)r:mapped x ->copy_end_inv x -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yed s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Yt5 y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ys7 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y3V copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1 Clear)K R Lf).
Qed.
End Window.
End QcS8.
Module QcS9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QbYq QYV Qbab QbIB QbT1 QbT6 QbT7 QC9 Q8K QbYp Qat QZ QT QU QkL Qoo QiP QWe Qan Qaa QbI Qah QaU QfJ QsP Qkt Q1l QQ QbO Qa9 QbF Qac Qai Qaq QJ Qaj QcS8 Qbl QY QN QG QdY Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiLd input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->Yem h ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YeN ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgU6 input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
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
pose proof(YgLd start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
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
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(YPp en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn) (proj1(proj1 Jz))HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9l h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgDS h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r(path_mapped _ _ _ _ Mh Next) (conj(YjV z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(YjV fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last) (cellP_data fin t ev rec addr _(f_equal(@Yx _) (eq_trans F Ft))Field)).
Qed.
End QcS9.
Module QcSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy Qjr QbT6 QbT7 QbYc QUt Qgi Qfb Qd5 Qan QaF Qaa QfI QaG QbI Qah QfJ QsP QP8 QcNi QcNj QdI QQ Qa9 QbF Qbd Qe8 Qwk Qac Qai QJ Qab Qaj QcS9 QcNc QcS6 QeK QN QJV QG QdY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiLe input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yem s ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In 60 YB2)by(cbn;auto 8).
refine(YiLb _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply Yo;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,Yep s ev p ->scratchStart<=w2n p ->rj_inv h ev rec tail l bs tx msg fence first y/\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(YFq s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:p<>(ev+n2w 32)%w/\p<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp p(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
refine(YiLd input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p D Visit Rh Order BufH Bh Floor U V(conj Cls(conj Unt(conj Rx Skip)))Lo _ Run Good Ty).
rewrite(f_equal(@memory _ _)Eq:memory h=memory s);exact(cellP_data s h ev rec p _(f_equal(@Yx _)Eq)Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep(ev+n2w 88)%w _ _)).
+destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left].
+rewrite Off by lia;lia.
- assert(Light:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:YiB9 ev msg ev 112)by(left;auto).
destruct(YiBK input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm&Code&x&last&Path&Mx&Jx&Ptr&Tail&Frame)].
+exact(proj2(proj1 Done)).
+pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(YiBM x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr(Y9l s ev rec Ms Fr Gap St Buf Ready h Eq(YgDS h ev(proj1 Mh)Warm Code)x Path)Tail Good)as(Q&Slot).
exact(Yed last y ev(f_equal(@Yx _)Frame)(proj2 Q)).
Qed.
End QcSA.
Module QcSB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qa5 QbI QaI QbF QJ Qab Qpg QcS5 QlS QN QcS7 Qai Qji Qhr QyX Qbr QaR Qan QaG.
Import QcSA BBCopy QeK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiLf(v:N):=(v=49 \/v=63 \/v=59) \/v=60.
Lemma YiLg input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->w2n YG<=w2n bs/\YmJ bs pl rows n bo arr tx log builder msg fence first a/\Yme a) ->YiLJ start head lower bs tx msg fence first Live YiLf.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor& (e&r&aa&ak&_&_&_&L) &Core).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeP(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(YiLc input ctxt s0 k a u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(YiLe input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D(Copy(or_introl Code))Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
Qed.
End QcSB.
Module Qx1.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC QcQ Qgs Qb7 Qat QT QcP QU QcH6 QcGt Qb4E QcH8 Qav QbS Qan Qao QcH7 QaV QaG Qah Qbg QQ QcR QkA Qbt QUN Qxv Qac Qai QdZ QRV Qcp Qaf QJ Q5W Q7y QcF QjA QY QN QG QbKp Qd2 Qad.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
  Definition YgM {F}(start:state 64 F)root en:=exists out,reached QG.entry_call start Yas out/\reached Yas out root en.
Lemma Y2F input ctxt s0 k root after p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start root after ->reached root after p en ->Ybc start pl ->exists nib,FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(out&R&Sub)To Bound.
pose proof(reached_trans _ _ _ _ _ _ Sub To)as Later.
destruct(YFp input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Yks input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Theorem YiLh input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start getter en ->reached QG.entry_call start getter en -> (forall x,reached getter en after_block_read x ->Yek(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter).
{ split.
- exact(Y9t getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yeoh en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfo3 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhoB en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(Y2F input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydy9 input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+destruct ProofBatch0118.QcH8.pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaS _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YiLi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start getter en ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya6 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya6 mid ev rec.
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
refine(YiLh input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhoC en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhoD en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->YgM start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc3 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qx1.
Module QcSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3q QcQ QbW QT Qag Qaw Qan Qah QQ QcR Qai Qaf QJ Qyr Qcr QaQ QN QG Qb3p Qcu Qg5 Qhu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YiLj body input ctxt s0 k en last lower bs tx msg fence first nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YZ en bs tx msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yaw en ->Yaw last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Inv as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YEA en last x rv C);[|exact Run].
apply(YEQ input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(YhV body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yrs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
}
refine(YOt en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H(proj1 Span)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte L(or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End QcSC.
Module QYi.
Import Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QT QU Qb4E QbS Qan Qah QaU QQ Qac Qai QdZ Qaq QJ Qyr QcSC Q7y QcF QjA QY QaQ QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcGt QcGu.
Section ReadLinks.
Variable deploy:prog 64.
Definition YiLk {F}(en:state 64 F)lower bs tx msg fence first owns:=forall site args x body ls rt r z,reached deploy en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YZ call bs tx msg fence first owns ->Yaw call ->Yaw z.
Theorem YiLl(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy ->YiLk en lower bs tx msg fence first owns ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->Yaw mid/\YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGu.pre_getter_checked])Yaw mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf1J s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut(proj1 Reg)Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiLj child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
Qed.
Theorem YiLm(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->YiLk en lower bs tx msg fence first owns ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YiLl Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val(fun _=>False)D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(fun _ E=>False_rect _ E)_ Sets Init Links)).
- split.
+exact(Y9t deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Included(fun _ E=>False_rect _ E)Key).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End ReadLinks.
End QYi.
Module QY4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qdo Qbk QT QU Qb4E QcK QQ Qac QdZ QdH QYi Qb96 QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem YiLn {F} deploy(Source:YWF deploy)(en:state 64 F)lower bs tx msg fence first(owns:word 64->N->Prop)arg:mapped en ->owns bs 80 ->owns tx 72 ->Ya en(strlit "addr")arg ->Yca 20 owns arg ->YiLk deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yeov deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y44 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf1b call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y44 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf1b call z bs tx msg fence first owns true YaJ dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
Qed.
End QY4.
Module Q22.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat QZ QT QU QTW Qdw QPz QcH4 QcGt QcH3 Qaw QbS Qan Qaa Qah QaE QQ QcGq QHe Qac Qai QbRB QcHW QdZ QJ QaW Qab Qaj Q5v QcH2 QC2 QcGw QcF QNh QcGr QjA QjQ Qb4F QcGu QY QaQ Qar QgC QG Qay Qd2 QaN QdR QcW.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Definition YiLo {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(seen:word 64->Prop):=let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall a,seen a ->w2n a+8<=w2n packet) /\ (forall(s t:state 64 F),mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhnd t bs tx msg fence first owns/\reg t/\forall a,seen a ->memory t a=memory s a) /\ Yhne en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen/\ Yhnm en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YiLp msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yai base packet stop in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in Ya en(strlit "msg")msg ->YDj en bs tx log msg fence first owns ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->forall target sender(YLA:word 64->N->Prop),let protected:=fun b len=>owns b len \/YLA b len in Yj en msg 32=Word target ->Yj en msg 16=Word sender ->YZ en bs tx msg fence first protected ->Yca 20 protected target ->Yca 20 protected sender ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in YiLo en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen/\ (forall st,caller_path(YoR(strlit "process_message"))Yfn st creation_body en ->lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem YiLq input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YA b len a) ->YbV bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n(YD bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->Yhp9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YiLp start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named(Seed&Names&Env&Zero&Loc&SenderSeed)Origin Root Run Time Room Fit Before Init target sender YLA protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init target YLA TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yo by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSs msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhn7 en msg fence a(proj1 Env)Field)|rewrite Yo by(pose proof(w2n_lt packet);lia);lia|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YA b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YA;lia]. }
assert(BroadKey:YhnA en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdZ en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:Yhnf en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Ymv(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YPX u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfq9 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhnd t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yho9 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(YoR(strlit "process_message"))Yfn st creation_body en ->lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>Yho7 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence) (path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))). }
assert(Hashed:Yhnr en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yho6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhnp input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhp7 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:Yhnm en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhns en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start M(Yab _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj(Yho8 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls))). Qed.
End Q22.
Module QcSD.
Import QRW.
Import Base Classical.
Import words.
Import panSem.
Import Qbs QZ Qaa.
Import alignment.
Open Scope N_scope.
Import QTW QdZ.
Definition YiLr(msg te a:word 64):=YSs msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition YiLs {F}(s:state 64 F)msg te owns:=Yhn8 s msg te/\Yj s msg 24=Word(n2w 0) /\ (exists key,Yj s msg 32=Word key/\Yca 20 owns key) /\ Yx9 s msg/\(exists sender,Yj s msg 16=Word sender/\Yca 20 owns sender/\aligned 3 sender/\owns sender 24).
Lemma YiLt {F}(s t:state 64 F)msg te owns:YiLs s msg te owns -> (forall a,YiLr msg te a ->memory t a=memory s a) ->YiLs t msg te owns.
Proof.
intros(E&Zero& (k&Addr&Q) &Loc&src&FromCell&Src)Keep.
split;[apply(Yhn9 s t msg te E);intros a W;apply Keep;now left|].
split;[unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(YI0 s t msg(Keep _(or_intror(or_intror(or_introl eq_refl))))Loc)|].
exists src;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.
Lemma YiLu {F}(s:state 64 F)msg te owns a:YiLs s msg te owns ->YiLr msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[Env|Rest];[exact(Yhn7 s msg te a(proj1(proj1 Seed))Env)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiLv {F}(s t:state 64 F)msg te owns h:YiLs s msg te owns ->w2n msg+176<=w2n h ->table_heap_frame s t h h ->YiLs t msg te owns.
Proof.
intros Seed Room Frame;apply(YiLt s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(YiLu s msg te owns a Seed W);lia.
Qed.
End QcSD.
Module QcSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfR QbRE QZ QT QU QcK Qao QbK QaU QaN QQ QcGq QcW QaI QdR Qac QbRB QcGn Qaq QJ QaW Qab Qaj QEP QcF QjV QbRD QY Qae Qbs Qcu Qv4 Qad QcGr Q22 QcSD Qt4.
Open Scope N_scope.
Local Example finish_body:Yoy(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s/\Yaw s).
Definition YiLw:= (forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry -> (forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->Yhnd t bs tx msg fence first owns/\linked t).
Definition YiLx:= (forall s t,reached creation_body entry(Yuo(strlit "increment_nonce")[Var Local(strlit "target")])s ->Yhnd s bs tx msg fence first owns ->linked s ->evaluate(Yuo(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition YiLy:= (forall q args s child ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yah r ->lower<=clock z ->linked call ->Yaw z/\YkO call z).
Definition YiLz:= (forall s ls rt child z,caller_path(YoR(strlit "process_message"))Yfn s creation_body entry ->reached creation_body entry Yfn s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycl,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiLs call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition YiM0:= (forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->Yhnl entry msg watch site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->linked site ->linked fin).
Theorem YiM1 last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->Yil entry(strlit "evm_empty") -> (forall s t fr,reached creation_body entry QaI.Ycl s ->evaluate(QaI.Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->YiLs entry msg fence owns ->(forall a,YiLr msg fence a ->watch a) ->YiLo entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiLw ->YiLx ->YiLy ->YiLz ->YiM0 ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed(Before&SavedMark&SavedNonce& (SavedProcess&SavedRestore) &SavedInstall)Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E((R&W) &Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb s t E W). }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s(((G&_) &_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I((R&W) &Old);split;[split|];[exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(Yut s t bs tx msg fence first owns _ _(proj1 R)Fr W).
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(YhnX entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhnd s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h&Ptr&A&Lim).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At(L&Old)Enter E Flow.
pose proof(YbI creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc&Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz&Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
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
assert(Result:reg done_/\Yaw done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yf1K site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaP _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:Yhnl entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj Bound(proj2 ExecInit))))))))).
unfold Ya;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G&C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result)a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg6M P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Ps&Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval(proj1 Ps))as(_&_&Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key&Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K)))Key).
- intros s t At Key(Ps&Old)Eval;pose proof(YaP _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhnh entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key(proj1 Ps)Owned Room Before SavedNonce Eval)as(Rt&Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbI creation_body entry Yfn s(strlit "process_message") [Var Local(strlit "msg")]Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc&Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc)Oc)as(Final&Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)Lc Final(YiLt entry(set_locals ls(dec_clock s))msg fence owns Fields(fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End QcSE.
Module QcSF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR Qag Qb6N Ql3 QbL QaG QQ QaI QaA Qb9 Qab QlO QEP QrL Qb6J QcF QjV Qn6 QN Qap Qae Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Lemma YiM2(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoN,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run(Reg&Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoN=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(YoN,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNJ _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(Yut s t bs tx msg fence first owns hp hp(proj1 Reg)Heap Links)].
apply(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Theorem YiM3(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s -> (~YAT s ->~YBy s ->Y1R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W). }
destruct(YaD YF driver s)as(k&Work).
destruct(classic(YAT s))as[Stopped|More].
{ destruct(proj2(Yev3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E(proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(Same fin t Back(YiM2 ep fin Me Owned Room Root(Same s ep E(proj1 Initial)))). }
destruct(classic(YBy s))as[Ready|Other].
2:{ exact(Yi0L bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial(Sites More Other)Run Cut). }
refine(proj2(YevH s t rv k G M Ready Run Work Same _ _(proj1 Initial))).
- intros x y Mx Root;exact(YiM2 x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YE en ev)by(change(YE(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yup en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(Yut en last bs tx msg fence first owns hp hp(proj1 Re)Frame W)].
refine(Yhp en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcSF.
Module QcSG.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QfR QgB QT QhA QfX QEH Qcw QaU QQ Qac QaB Qb9 QJ Qab QlO QcPc QrL QcF QjV QN Qyy Qaz Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Local Abbreviation move:=(YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Lemma YiM4 s t:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YxA,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run(R&ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YX6 en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(Yup en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split.
- exact(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s(set_locals(locals s)u)hp Ms Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.
Definition YiM5(ep:state 64 F)lower:=forall en r z,reached Yf8 ep finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->L z.
Lemma YiM6 ep t lower:mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yf8,ep)=(None,t) ->lower<=clock t ->G ep ->YiM5 ep lower ->L t.
Proof.
intros M Own Room Arm Cut(Reg&Links)Body.
destruct(YbMR _ _ _ _ _ _ _ _(reached_root Yf8 ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg7c _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ split;[exact(Ygs ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(Ycb ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcU ep u(strlit "err2"))Exit(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge)).
- apply(move last(YcU ep u(strlit "err2"))End).
exact(YiM4 h last(path_mapped _ _ _ _ M Caught)Own Room Hand(move z h H(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge))).
Qed.
End Driver.
End QcSG.
Module QcSH.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbk QZ QkU Qaa Qey Qcv Qaz5 QN Qar Qau QaT Qae QdS QbA Qa0 Qfj QcI Qcu.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YiM7 {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:YHg s bs tx msg fence first hp old fresh warm owns -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yaw s ->Yaw t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaJ) ->Yj s base(record_offset spec)=Word(Yq r) ->YaR s hp r ->YaR t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\ Yj s base(record_offset spec)=Word(Yq item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybo s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(Yrr t hp top r Grow);apply(YeM s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yh7 s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists top,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaJ q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
Lemma YiM8 {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:YHg s bs tx msg fence first hp old fresh warm owns -> (forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a) -> (forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Yaw s ->Yaw t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H&_&_&_&_&_&_&_&Bs&Ts&_).
refine(YiM7 s t bs tx msg fence first hp hp old fresh warm owns L Cold _(N.le_refl _)_ _ Dom Byte);unfold Yn;now rewrite Keys.
Qed.
End QcSH.
Module QcSI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qao QJ QcF Q8j QN Qcu.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Opaque evaluate Yi guestAst.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
End Merge.
End QcSI.
Module QcSJ.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Q8d QcF QN Qau QaT.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Rollback.
End QcSJ.
Module QcSK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qpa QU QcK QbL Qao Qakh Qaki Qam QaG QaU QQ QUk Qi0 QaA QdH QbJ QJ QcSH Qyr Q7S QcF Q9Z Q8p Qaz5 Qbi QN Qar Qyv Qap Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Lemma YiM9(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->YE s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybb(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybb(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yaw s ->Yaw t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original)Links.
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ydef s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaD YF(Yh guestFn_set_retdata)s)as(k&Work).
destruct(Yddo s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)as(_&Keys&_&Keep).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(YqX ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct Tables as(h&old&fresh&warm&L).
change(YHg s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
refine(YiM8 s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YA in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _(or_introl I))b n0 Seg)as Far.
unfold YU in Far;destruct Far;[right|left];lia.
Qed.
Theorem YiMA(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->YE x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybb(strlit "ev")144)=Some(ValWord dst) /\ YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yah r ->reg call/\Yaw call ->reg z/\Yaw z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow(Reg&Links).
split.
- exact(proj1(Yg5w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun _=>False)x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad)Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YHg call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YEJ x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Yoy(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qyv.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfC val Shape)as(len& ->).
destruct(YcN x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(YqX ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y9k call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yf1J call z bs tx msg fence first hp hp owns packet bytes(proj1 Reg)Ptr _(N.le_refl _)Room(or_introl Owned)_ _ Dom Byte _ Links).
*unfold Yn;now rewrite G.
*now rewrite G.
*now rewrite G.
*intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+destruct(YDF call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YiM9 call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(Ydef call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Yddw call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydds hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(Yf1J call z bs tx msg fence first hp top owns packet bytes(proj1 Reg)Ptr _ ltac:(lia)Room(or_introl Owned)_ _ Dom Byte(fun a Bound _=>Keep a Bound)Links);unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End QcSK.
Module Qoi.
Import Qi5 Qb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgB QcK Q2i QOW Qcw FrameIterationWork QbL Qao QaG QbK QaU QQ Qpx Qi0 Qac Qb9 Qaq QJ QaW Qab Qaj QcSG QlO QcF QY QN QS6 Qnw Qco Qcu.
Import Q9g QfU SiteTracker QAJ QR0 QbxL.
Import QcKH QcKI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcSI QMX QG QT QU QCh Q7S QcSK Q7Y QdH QQp.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let step:=fun s t=>G s ->G t.
Lemma YiMB(p:prog 64)x y o:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Yesp x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room(Keys&Words)E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
exact(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp M Owned Room Dom Byte Ptr Keys(fun p B=>Words p ltac:(lia))R).
Qed.
Definition YiMC(root:prog 64)(start:state 64 F)lower:=forall site args x body ls rt r z,reached root start site x ->YN site(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Definition YiMD(call z:state 64 F) :=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\ Yfp call h kid ac sk/\Ybi call kid msg/\G z.
Definition YiME(z:state 64 F) (call:state 64 F) :=G z/\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.
Definition YiMF(r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=if bool_decide(f=strlit "set_retdata")then G call ->exists ev,YE x ev/\YH ev/\ (args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg5u bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YJn(memory call)child 168 264/\YJn(memory call)child 176 272) ->G call ->YiMD call z else if bool_decide(f=strlit "incorporate_child_on_success")then G call ->exists parent,YE call parent/\YH parent/\(~YetH call parent ->YiME z call)else if bool_decide(f=strlit "create_finish")then G call ->exists child,YE call child/\YH child/\ (forall v,r=Some(panSem.Return v) ->Yi01 call bs tx msg fence first child)else step call z.
Lemma YiMG initial site x body ls rt f args r z lower:mapped initial ->reached QG.entry_call initial site x ->YN site f args ->lower<=clock z ->mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->empty_word x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YF4 call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->YiMF r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold YiMF in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(YiMA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qari.Ye2B x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg5v bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcN x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YiMB _ call z _ Mx Owned Room(Yet8 call z child rv Mx Ch Ac St Body)Body R).
*destruct(Site Different R)as(_&_&_&_&_&_&_&_&_&_&_&Post);exact Post.
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child&Active&Placed&Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yi02 call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcN x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(YetH call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(YiMB _ call z _ Mx Owned Room(proj1(YetI call z parent rv Mx Active Placed Zero Body))Body R).
Qed.
Definition YiMH(en:state 64 F)lower:=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YAY f with|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiMF r x call z f args|finish_stack|finish_copy=>G call ->YQh x f args|_=>True end.
Theorem YiMI(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcw.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->YiMC Qcw.finish_body en lower ->YF4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcw.finish_body ->Yi07 en bs tx msg fence first ->YiMH en lower ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcw.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QfU.Yxm Qcw.finish_body en P Qcw.finish_body).
{ refine(Yet6 Qcw.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YiMB _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YiMB _ x y o Mx Owned Room _ E).
split.
2:{ destruct(YfPx en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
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
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YQh x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YAY f)eqn:Kind.
- left;unfold YQh;rewrite Kind;exact Logic.I.
- left;unfold YQh;rewrite Kind;exact(YfPx en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhGJ f Kind)in Here;exact(Yfri en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
+assert(Other:YiMF o x(set_locals ls(dec_clock x))y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi06 en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(YiMG initial site x body ls rt f args o y lower M0(reached_trans _ _ _ _ _ _ Root At)Here(Time _ _ _ _ Inside Body)Mx Owned Room(YrK _ _ _ _ _ At EmptyAtEntry)Enter Body End(Yi03 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcw.finish_body body _ Inside All)Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YiMB body(set_locals ls(dec_clock x))y o Mx Owned Room(Yet1 x y f args body ls rt o Mx(YrK _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition YiMJ(ep:state 64 F)lower:=forall en r z,reached Yf8 ep Qcw.finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->YiMH en lower/\Ycp z.
Theorem YiMK initial a ep lower:mapped initial ->reached QG.entry_call initial Ybq a ->mapped a ->empty_word a ->owns packet bytes ->w2n msg+176<=w2n packet ->reached Ybq a Yf8 ep ->YiMC Yf8 ep lower ->YF4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 -> (forall en,Yl en=Yl ep ->Yi07 en bs tx msg fence first) ->YiMJ ep lower ->YiM5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers&Stack).
split;[|exact Stack].
pose proof(reached_trans _ _ _ _ _ _ Arm Here)as At.
refine(YiMI initial en z r lower M0(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At) (YrK _ _ _ _ _ At Empty)Owned Room _(Yi03 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 _ _ Here All) (Frames en Entry)Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y(reached_trans _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End Qoi.
Module QcSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR QgB QdQ QJ3 QU Qb9D Qge QaF FrameIterationWork QQ QcW QaI Qac Qb9 QJ QcSE QlO QcSF QjK QcF QjV QcGr QY QN Qcu.
Import Qoi QMX Quv Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YiML(s:state 64 F)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->G ep ->YkO a ep ->reached Ybq a Yf8 ep ->YiMC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 ep lower ->YF4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->L b).
Theorem YiMM entry s lower watch:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->reached creation_body entry driver s ->Yhnj entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiLy entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->YF4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->YiML s lower ->Y1R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YetV a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep/\YkO a ep).
{ refine(Yf1w a ep(fun s=>G s/\YkO a s)lower(proj1 Ma)_ _ Epi Time(conj Ga(Ynk _ _ eq_refl))).
- intros x y Q((Rx&W) &Px);split;[|exact(Yps a x y Px(Ynk x y Q))].
split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(Ycb x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz(Gc&Pc).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(YhoZ a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Gc)as(Lz&Pz).
split;[|exact(Yps a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz(proj1 Gc)))|exact Lz]. }
destruct Post as(Ge&Protected).
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMN ep b Run)].
exact(YiM2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YI _ _ _ _ Epi Ma)Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path).
2:{ exact(Yi03 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path))All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz(proj1 Gc)))|exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End QcSL.
Module QcSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbVl QgG QcM QEf Qag Qaw QbZ Qan QaF Qa5 QaG QbI Qcs Qm8 Qbr QQ QaI Qbd Qac Qai Qcj Qb9 QJ Qab QrL QY QN QG QE1 Qae Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YiMN input ctxt s0 k head pre s t lower v hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head Yz s ->Qbr.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->YbX start pre ->Yn s hp ->w2n hp<=w2n Yy ->Ycp s ->Ym8 s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->Ycp t/\ (forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yab guestAst _ s0 D)as Base.
destruct Bank as(ev&rec&tail&root&stack&X0&_&_&_&_&Buf0&_).
pose proof(Yma start pre Yb7 lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y7 s)by(change(Y7(Yl s));now rewrite Eq).
assert(X:YaB s ev rec)by(change(YaB(Yl s)ev rec);now rewrite Eq).
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);now rewrite Eq).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E&R&_);unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgDX input ctxt s0 k s t v ev rec hp D Site Kind(YT4 start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+exact(Yap _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End QcSM.
Module Qp4.
Import Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qlt Qat QT Qdw QbS Qan QaF Qah QQ Qac Qai Qb9 QJ QaW Q3b QYi QY4 Q17 QjK QcF QjA QY QN QgC QG Qay Qd2 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiMO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start root site ->reached QG.entry_call start root site ->reached root site Yz a ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Ynu owns a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let live:=fun x=> (YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycp x in live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Live as(Ga&ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out))))))) (YiFu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec a b current target(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Route))Fr Small Gap Owned Room Fetch Fit Link Field _(conj Ga St)E)).
intros x z v Here Name((R&Prev) &Stack)Run.
assert(Cut:lower<=clock z)by(pose proof(YaP _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(reached_trans _ _ _ _ _ _ Route Here)as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgM start(Yh guestFn_get_account)x).
{ destruct Packet as(out&A&V);exists out;exact(conj A(reached_trans _ _ _ _ _ _ V Get)). }
split.
- exact(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub(ex_intro _ target(conj Name Query)) (YiLn _(or_intror(or_introl eq_refl))x lower bs tx msg fence first owns target(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- exact(YiLi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem YQD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start root site ->reached QG.entry_call start root site ->reached root site Yz a ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Ynu owns a ->evaluate(Yz,a)=(None,b) ->lower<=clock b -> (YbB a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw a) /\Ycp a ->Yfk a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(YiFq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b Live _).
intros wide Incl Init.
refine(YiMO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room(fun p len H=>Incl p len(Sub p len H))KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current&target&Fit&Link&Field&Small&Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p&len&R&C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End Qp4.
Module Qo2.
Import Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat QgB QT QdQ QU QbS Qge Qan QaF FrameIterationWork QaG Qah Qnh QQ QaI Qac Qai Qb9 QJ Q3b QcSL QjK QcF QjA QY Qaj QZ QN QG Qa3 Qd2 Qcu.
Import QcPc QcPa QgC Qg6 QcPZ Qdw QcPb Qay QlO QcSG Qoi.
Import QcSM QgG Qe5 QcM BBCopy QkT QgA Qbr QaR Qa5 Qab.
Import QcKI Qp4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YiMP(start s:state 64 F)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->G ep -> (exists pre,Qbr.driver_prefix s pre/\Yan Yaq pre=true/\ lower+1<=clock pre/\Yl a=Yl pre/\YbX start pre/\ Yi08 pre bs tx msg fence first) /\ YiMJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a -> (List.In(w2n op)YfP ->YiFv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\ (~List.In(w2n op)YfP -> (exists pre,Qbr.driver_prefix s pre/\Yan Yaq pre=true/\ lower+1<=clock pre/\Yl a=Yl pre/\YbX start pre) /\ ((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->Yem a) /\ ((w2n op=82 \/w2n op=83) ->forall ev,YE a ev ->YL5(memory a)ev=true))).
End Driver.
Theorem YiMQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yh6 start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start root site ->reached QG.entry_call start root site ->reached root site driver head ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall ev,YE head ev ->Ybk head ev 16=0) ->Ynu owns head ->YiMP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start head lower ->YiML bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead(Finish&Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre&_&_&_&Same&Bank&Seed) &Calls).
pose proof(YiMK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a ep lower M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At)ltac:(destruct Start as(_&ev&rec&Fr&Small&Gap&Ev&Cur&Empty&_);exact Empty) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room Path Restore All(fun en Entry=>Yi09 start pre a ep en bs tx msg fence first(proj1(path_mapped _ _ _ _ Mhead At))Same Bank Seed Epi Kind Entry Protected)Calls)as Body.
pose proof(YI _ _ _ _ Epi(path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(YiM6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ep b lower Mep(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Route.
destruct(classic(Yk0 op))as[Ar|NotAr].
{ exact(YiFn input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op D M0(reached_trans _ _ _ _ _ _ Root Route)Ar Fetch E Digit ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(YiFl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a b M0(reached_trans _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(YiFp input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(reached_trans _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live). }
pose proof(YgAk a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71/\Ynu owns a))as[(Byte&Identified)|Missing].
2:{ assert(Operands:forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YeqX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:Yx a<>Yx head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,YE a ev ->YE head ev)by(unfold YE;now rewrite Gl).
destruct Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybk,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write&Read).
destruct(classic(List.In(w2n op)YfP))as[Writer|Reader].
{ exact(YiFy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op lower Fetch(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Route)) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room(Write Writer)E Time Live). }
destruct(Read Reader)as((pre&Prefix&On&Cut&Eq&Bank) &Copy&Store).
assert(Kind:Ym8 a(w2n op)).
{ unfold Ym8.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(YiFo input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(reached_trans _ _ _ _ _ _ Root Route)_ E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(YiMN input ctxt s0 k head pre a b lower(w2n op)hp D M0 U P(reached_trans _ _ _ _ _ _ Root Head)At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post&Keys&W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(YiMO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End Qo2.
Module QcSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qhr QbSE Qg8 Qb1 QbC4 Qa5 QaG QaJ QbCD Qcs QbCM Qbr QaR QaI Qac QJ QY QaL QN QtN QG QbSF QbC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiMR(head:S)bs pl rows n bo arr tx log builder msg fence first:Yam head bs pl rows n bo arr tx log builder msg fence first -> (forall child,YE head child ->Ybi head child msg) ->forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,YmJ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->YmJ bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(ev&rec&a&b&Fr&Lo&Gap&Stack&_&Rows&_).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.
Theorem YiMS input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ym4 start lower ->Yhgi start lower ->reached QG.entry_call start driver head ->Yam head bs pl rows n bo arr tx log builder msg fence first -> (forall child,YE head child ->Ybi head child msg) ->forall pre,Qbr.driver_prefix head pre ->Yan Yaq pre=true ->lower<=clock pre ->YmJ bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head pre Past));lia).
destruct(Awh head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&_).
pose proof(YiMR head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg9q start head C0 At)as(x&y&_&Cy&Rx&Sy&Fr).
pose proof(Yo5 bs pl rows n bo arr tx log builder msg fence first head y(eq_sym Fr)Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia)bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin&Oth).
apply(Yo5 bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)pre eq_refl).
refine(YIQ bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(reached_trans _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(YfH1 s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)YfHK))as[Ar|Nar].
{ exact(YfHM input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(YfHi input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(YfH5 s op Res)as R0.
apply Yg9r;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QcSN.
Module QrV.
Import Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qlt QdU QcM Qcn FrameIterationWork Qa5 Qbr QaR QaI QbF QaA QJ QjP QQr QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcSN.
Definition YiMT {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->YbE(dec_clock x)y j ->YiEd x ->Yfk x y bs tx msg fence first.
End QrV.
Module Qp1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qkh FrameIterationWork Qa5 Qbr QaR QaI QJ QN.
Import QhE QCZ QlL Qov QJx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YiMU {F}(P:state 64 F->Prop)head x:live_history P head x ->live_history(fun u=>P u/\live_history P head u)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition payment_packet {F}(start:state 64 F)bs tx msg fence first x:=Yvh start x/\Ys2 x msg/\YsS x bs tx msg fence first/\YuH x.
  End Qp1.
Module QiH.
Import QZ Qq2 QeY QcKU Qpg Qeb QqM Qj1 Qb8 Qb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy Qe5 Qg6 QcM QgB QdQ QU Qge QaF FrameIterationWork Qa5 QaG Qnh Qbr QaR QaI Qb9 QJ Qaj Qo2 QlO Qoi QjP QcPc QjK QcF QN QG Qa3 QkT Qcu.
Import QhE QaQ QgC QaC Qat Qdw Qay Qan Q1x Qqg Qab Qd7 Qjw QQ QcPe Qna QcPX QY QrV Qb1 Qjp Qp1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiMV {F}(Live:state 64 F->Prop)head bs msg x:=payment_history Live head x/\Ypo head bs msg x.
Definition YhO {F}(start head:state 64 F)bs pl rows n bo arr tx log buf msg fence first(Live:state 64 F->Prop)x:= (YbX start x/\You bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\(Ypo head bs msg x/\Yj x msg 32=Yj head msg 32) /\ (Qbr.driver_prefix head x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition YiMW {F}(start:state 64 F) (lower:N) :=forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop),let Live:=fun s:state 64 F=>(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycp s in reached QG.entry_call start driver head ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) ->YZ head bs tx msg fence first owns ->Yjv head msg owns -> (forall child,YE head child ->Ybi head child msg) -> (Yn2(Yc8 head) ->Ypo head bs msg(Yc8 head)) ->YkM head lower Live -> (YiLH head(lower+1)bs tx msg fence first Live/\ YiLK start head(lower+1)bs tx msg fence first Live pl rows n bo arr log buf/\ Yi0v start head(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(fun x=>payment_history Live head x/\You bs tx msg fence first x/\Ypo head bs msg x) /\ YiHA start head(lower+1)bs tx msg fence first(payment_history Live head)pl rows n bo arr log(BuilderKeyBuffer buf)) -> (YiMT start head(lower+1)bs tx msg fence first(payment_history Live head) ->YiG5 start head(lower+1)bs tx msg fence first(YiMV Live head bs msg)) /\ (((YiEn start head(lower+1)bs tx msg fence first(YiMV Live head bs msg) ->Yi0i start head(lower+1)bs tx msg fence first(YiMV Live head bs msg)) ->Yi0f start head(lower+1)bs tx msg fence first(YiMV Live head bs msg)) ->forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YiMX(start s:state 64 F)lower:=YkM s lower L/\ (YiLK start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiHD start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\ YiMT start s(lower+1)bs tx msg fence first(payment_history L s) /\ (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->G ep ->YiMJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Lemma YiMY(start s:state 64 F)lower:code start=Yi ->reached QG.entry_call start driver s -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkM s lower L -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->YiLH s(lower+1)bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(YiG2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:YiLH s(lower+1)bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)YnS) ->Yem a).
{ intro Need;exact(proj1(YHi start a x Code(reached_trans _ _ _ _ _ _ At Here)Eq(Fuel x Past On ltac:(lia)Hist a op Eq Here Fetch(or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia) (ex_intro _ x(conj Past(conj On(conj Time(conj Eq Hist))))) (YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx)_).
revert Copy Writer;generalize(w2n op);clear - a;intros v Copy Writer.
unfold YPz.
destruct(classic(v=60 \/List.In v YnS))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.
Lemma YiMZ(start s:state 64 F)lower:YiMW start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkM s lower L/\ (YiLK start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiHD start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\ YiMT start s(lower+1)bs tx msg fence first(payment_history L s) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step)Dispatch.
destruct Move as(Packet&Access).
destruct(YiHE start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L At ltac:(pose proof(proj1 Geo);lia) (fun x H=>Yet x bs tx msg fence first _ owns(proj1(proj1(proj1 H)))Sub)Access)as(LoadAt&Edges).
pose proof(YiMY start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel(conj Pass(conj Packet(conj LoadAt Edges))))as(Build&Prefix).
pose proof(YiG9 start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:YiFi start s(lower+1)bs tx msg fence first(YiMV L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next(proj1 Lx) (proj1 Ly)). }
pose proof(YiG7 start s(lower+1)bs tx msg fence first(YiMV L s bs msg) (fun y H=>ex_intro _ owns(proj1(proj1(proj1(proj1(proj1 H))))))Meter(Build Step))as Other.
pose proof(YiG3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(Ypo s bs msg)M Own Room Empty Target Balance Dispatch Other)as Ready.
assert(Reduce:(YiEn start s(lower+1)bs tx msg fence first(YiMV L s bs msg) ->Yi0i start s(lower+1)bs tx msg fence first(YiMV L s bs msg)) ->Yi0f start s(lower+1)bs tx msg fence first(YiMV L s bs msg)).
{ intro Lift;exact(YiFj start s(lower+1)bs tx msg fence first(YiMV L s bs msg)Meter(Lift Ready)). }
exact(Prefix Reduce).
Qed.
Lemma YiMa(start s:state 64 F)lower:YiMW start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YiMX start s lower ->YiMP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step&Finish&Dispatch).
pose proof(YiMZ start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymn _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre&Past&On&Cut&Same&History).
destruct(Heads pre History On Cut)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank(Yi0B bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns(or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre&Past&On&Cut&Same&History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)YgAY ->Yem a/\forall ev,YE a ev ->YL5(memory a)ev=true).
{ intro Range;exact(YHi start a pre Code(reached_trans _ _ _ _ _ _ At A)Same(Fuel pre Past On Cut History a op Same A Fetch(or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)YgAY)by(unfold YgAY;cbn[List.In];intuition congruence).
+exact(proj1(Span Range)).
+exact(proj2(Span Range)).
Qed.
End Driver.
End QiH.
Module QcSO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsJ QbsK Q9c Qbiu Qat Qb1 QHU QZ QT QA9 QVa QU QC0 Qaa Qao QaG QbI Qql Qn2 QQ Quz QaA QN Qap Qa3 QfS QPw QR9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import QcI QDO QUA Qi5 Qab.
Theorem YiMb {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yy8 u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yir,u)=(None,z) ->source_work YF Yir u=Some k ->Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\ forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:Yfp u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u floor a Mem Dom Byte Ra)(conj(Yid s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(Yoq s u child msg Mem Links)as Lu.
destruct(YeWR u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Post|split;[exact Vz|]].
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(YeWQ u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Name Fc Ru Lu L Call W)as(_&_&Keep).
pose proof(proj1 L)as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.
Theorem YiMc(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YlW u parent previous ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaD YF Yir u)as(k&W).
destruct(YiMb s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia&Va&High).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YBX parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNn a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
destruct(Yh6Q bs pl rows n bo arr tx log builder msg fence first c t YA1 parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Pay.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXs u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybk,Yj;rewrite !High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh6N a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End QcSO.
Module QcSP.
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
Import Qat QZ QU Ql8 Qaa Qao QaG QrP QbI QaP Qql Qn2 QUA QQ QbAB Qzs Quz QbAO QaA Qto QJ Qbv Q4P QN QSd Qap QdY Q84 QzM QbRe QR9 QcSO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YiMd {F}(s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n child+280<=w2n parent ->Yf6d u parent bs pl rows n bo arr tx log builder msg fence first ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(None,v) ->w2n child+280<=w2n previous ->Yad s parent ->YxJ v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yj;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yir \/f=Ydl) ->evaluate(f,u)=(None,z) ->Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\Yf5x u z parent).
{ intros f z Case Run.
assert(Post:Yer z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yy8 z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,Ynv i ->Yj z parent i=Yj u parent i)).
{ destruct Case as[->| ->].
- destruct(YaD YF Yir u)as(k&W).
destruct(YiMb s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz&Vz&High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yj;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(Yf6e u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm M Fr Above Name(proj1 Active)L(Sites _ _ _ _ L)Run)as(top&_&New&St&Fields&_).
pose proof(conj St(proj2 New))as Iz.
split;[exact Iz|split].
+left;rewrite Fields by(unfold YBe;cbn;tauto);unfold Yj;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YBe;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(Yjm u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf60 u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yer v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yy8 v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg80 p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ymr key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YfRn v parent previous(Y8(memory s)rec 80) (Y8(memory s)rec 72) (YI _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,Y8;unfold Yj in Fields.
rewrite !Fields by(unfold Ynv;auto);rewrite Mem.
destruct Original as(fp&Fp&Lo&Room&End).
destruct Joint as(_& (e&rr&aa&ak&_&_&_& (Ac&_&_&Stack0) &_) &_).
unfold YE in Ac,Ch;rewrite Ch in Ac;injection Ac as<-.
destruct Stack0 as(base&sp&cap&cursor&top&_&_&_&_&_&_&_&_&Fc&_&Ct&Bound).
rewrite Fp in Fc;injection Fc as<-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yj in Fields;rewrite Fields by(unfold Ynv;auto);rewrite Mem;exact Fit.
Qed.
End QcSP.
Module QcSQ.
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
Import QbsW QbsK Q9c Qbiu Q95 Qat QZ QA9 QU QC0 Qye Ql8 Qao QfI Qql QUA QQ Qzs QbAO QXV QeK QN QfS Q84 QbsZ Qbc8 Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiMe(u v:state 64 HostMemory.HostMemory)child parent previous o tail bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YlW u parent previous -> ((tail=YuQ/\Yj u parent 216=Word(n2w 0)) \/tail=YJG) ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->Yf6d u parent bs pl rows n bo arr tx log builder msg fence first ->evaluate(Seq Ydl tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(Yqs Ydl tail _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf6e u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&New&St&Fields&_).
assert(Ic:Yer c parent previous bs pl rows n bo arr tx log builder msg fence first)by exact(conj St(proj2 New)).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
pose proof(Yh6r u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> &Zero)| ->].
- assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBe;cbn;tauto);exact Zero).
destruct(Yh6Q bs pl rows n bo arr tx log builder msg fence first c v YuQ parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(_&Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o(YI _ _ _ _ Succ Mu)Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,Ybk in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QcSQ.
Module QcSR.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QgB QT QhA QfX Qcw QaU QQ Qac Qb9 QJ Qab QlO QcPc QrL QcF QN Qyy Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiMf {F}(s t:state 64 F)p:mapped s ->w2n p<scratchStart ->evaluate(YxA,s)=(None,t) ->Ycp s ->memory t p=memory s p.
Proof.
intros Ms Below Run(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
exact(proj2(Yup en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.
Theorem YiMg {F}(ep t:state 64 F)p lower:mapped ep ->w2n p<scratchStart ->evaluate(Yf8,ep)=(None,t) ->lower<=clock t -> (forall en r z,reached Yf8 ep finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->memory z p=memory en p/\Ycp z) ->memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(YbMR _ _ _ _ _ _ _ _(reached_root Yf8 ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg7c _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit) (eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep&Stack).
assert(Sh:Ycp h)by(change(Ycp(Yl h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End) (eq_trans(YiMf h last p(path_mapped _ _ _ _ M Caught)Below Hand Sh) (eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End QcSR.
Module QcSS.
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
Import QcC QQm QbFG Qvk QaE Qab Qcv Qq2 QeG QcKF QcL0 QeK Qgg Qar Qau.
Open Scope N_scope.
Import ListNotations.
Lemma YiMh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:Ykj s bs pl rows n bo arr tx log builder msg fence first -> (forall ws item,Yaz s ws item ->forall c k,YV item c k ->YU log YP c k) -> (Ycx s bs tx msg fence first frames ->Yhzu s msg frames) -> (byte=84 ->Ycx s bs tx msg fence first frames) -> (byte=85 ->exists floor kb address lo,w2n log<=lo/\ (exists inner,YbK s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner/\ (forall q,List.In q inner ->lo<=w2n(Yq q)) /\ write_guard s bs tx msg fence first frames address inner/\ forall ws item,Yaz s ws item ->forall r,List.In r inner ->forall b len c k,YV item b len ->YV r c k ->lo<w2n b+len ->YU b len c k)) ->YiHC bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws&item&Gaps&_&Cache&_).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns& (hp&old&fresh&warm&_&_&_&_&TF&FM&_) &Above).
intros h w q Witness b len c k(p&r&I&Rel)Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer(Yl s)s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
pose proof Cache as(top&_&_&_&_&K' & (_&Sl') &_&_&B' &V' &Str' &T').
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Ya8 s h top q item(conj B(conj V(conj Str(YKF _ _ _ _ _ _ T)))) (conj B'(conj V'(conj Str'(YKF _ _ _ _ _ _ T'))))_).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor&kb&address&lo&Low&inner&Rows&Registered&OK&Clear).
exists ws,item,kb;split;[exact Cache|split].
+exact(Before ws item Cache).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Yue s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases(w2n b+len)lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.
    End QcSS.
Module QYA.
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
Import QcC Qat QPg Qy9 Qvk QbQy Qxr QaE Qb4h Qq2 QeG QcKF Q5T QcSS QcL1 QeK QlS QaL Qar Qau Qae.
Open Scope N_scope.
Import ListNotations.
    Definition YiMi {F}(s:state 64 F)prior(region:word 64->N->Prop):=forall hp q,Yn s hp ->Ybj s hp q ->Ygm prior(Yq q) ->Yau region q.
Definition YiMj {F}(s:state 64 F) (frames:list(word 64*word 64))bs tx msg fence first lo b len:= (Ycx s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\YeP s p b len) \/ (lo<w2n b+len/\exists ws item,Yaz s ws item/\YV item b len).
Lemma Y9O {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo prior:Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2 lo prior ->exists inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner/\ (forall q,List.In q inner ->Ygm prior(Yq q)).
Proof.
intros(rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv)Floor.
destruct(Yg5O prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YxE s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.
Theorem YiMk {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first byte:Ykj s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall ws item,Yaz s ws item ->forall c k,YV item c k ->YU log YP c k) -> (Ycx s bs tx msg fence first frames ->Yhzu s msg frames) -> (byte=84 ->Ycx s bs tx msg fence first frames) -> (byte=85 ->exists address lo prior,w2n log<=lo/\ Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YS2 lo prior/\ YiMi s prior(YiMj s frames bs tx msg fence first lo)) ->YiHC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(YiMh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address&lo&prior&Low&Live&Floor&Gap).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _(Reg q I))|]].
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
assert(Clear:forall q,List.In q inner ->Yau(YiMj s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m(-> & ->)Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.
Lemma YiMl {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf address msg fence first lo prior:Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2 lo prior ->Ycx s bs tx msg fence first frames ->YiMi s prior(YiMj s frames bs tx msg fence first lo) ->YSZ s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
refine(Yi2U s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
intros q I b len c k Rel Seg.
exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)b len c k(or_introl(conj R Rel))Seg).
Qed.
End QYA.
Module Qgz.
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
Import QcC Qyx Qb3 Qat QZ Qy9 Qa5 QbR QaE Qbr QaR Qb4h QpS Qab Qaj Qq2 QeG Qpg QYA QeK QlS Qoq QaL Qar Qau Qae QhE Qnn.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
  Definition YiMm(s:state 64 F)frames lo b len:= (Ycx s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\YcK s p b len) \/ (lo<w2n b+len/\exists ws item,Yaz s ws item/\YV item b len).
Definition Y1P(s:state 64 F) (frames:list(word 64*word 64)):=forall ws item,Yaz s ws item ->forall p r,List.In(p,r)frames ->forall base len,YcK s p base len ->forall d size,YV item d size ->w2n msg+176<=w2n d ->YU base len d size.
Definition YfX(s:state 64 F)frames:=Ykj s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall ws item,Yaz s ws item ->forall c k,YV item c k ->YU log YP c k) /\ (Ycx s bs tx msg fence first frames ->Y1P s frames) /\ exists address lo prior,w2n tx<=lo/\ Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YS2 lo prior/\ YiMi s prior(YiMm s frames lo).
Lemma YgL x y frames:Yl y=Yl x ->YfX x frames ->YfX y frames.
Proof.
intros E((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&State&Floor&Gap).
assert(Mem:memory y=memory x)by exact(f_equal(@memory _ _)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals _ _)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs _ _)E).
assert(B:be y=be x)by exact(f_equal(@be _ _)E).
assert(MG:Yx y=Yx x)by(unfold Yx;now rewrite Mem,Gl).
pose proof(fun w q H=>YpV y x w q H(eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(Yi3 y x bs tx msg fence first frames(eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,YcK y p b len ->YcK x p b len).
{ unfold YcK,YeP,Yj;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(YoJ _ _ _ _ E Place)(conj(YpV _ _ _ _ Cache MG Dom B)_))).
exact(Ya3 x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q(Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C)w q(Back w q H)p r I b len(Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(YJ6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:Yn x h)by(unfold Yn;rewrite<-(f_equal(@globals _ _)E:globals y=globals x);exact H).
assert(Rs:Ybj x h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 y x h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl); [symmetry;exact(f_equal(@memaddrs _ _)E)|symmetry;exact(f_equal(@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C&p&r&I&L)|(Above&w&it&K&S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.
Theorem YiMn:w2n log<=w2n tx -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,YaI x ev rec tail ->YfX x((ev,rec)::tail)) ->YiLK start head lower bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order(_&R)Logs Clean child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
pose proof(R child rec _ Chain)as All.
refine(YiMl x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+refine(YfGX _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(YgL x a _ E(Heads x Past On Time L H ev rec tail Chain))as(Owner&Loc&High&Write).
refine(YiMk a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+intro Byte;destruct Route as[(_&R)|(Wrong&_)];[exact R|lia].
+intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap).
exists address,lo,prior;refine(conj(N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End Qgz.
Module QcST.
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
Import QcC Qoh Qfk Qat QZ QDz QvH Qy9 QaE Qm4 QxQ Qcv Qgz QeK Qoq Qbi QaL Qau Qbs Qnn.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem YiMo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:YfX bs pl rows n bo arr tx log buf msg fence first s frames ->table_heap_frame s t hp stop ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) \/w2n hp<=w2n b) ->YfX bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
pose proof Cache as(h&H&_&_&BaseWs&W).
pose proof(Yde s hp h Ptr H)as Same;subst h.
pose proof(YlB s hp ws item BaseWs W)as Fit.
assert(Live:Yaz t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(YiR s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg(_&End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(YtW s t _ _ _ _ _ _ hp stop Tables Frame)))).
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
exists address,lo,prior;split;[exact Low|split].
{ exact(Yer1 s t hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Yde s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YDQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcF s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybj t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Ya8 t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcST.
Module QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QeR QhU QbVn Qag QaE Qm4 Qfd QJ Qgz QcST QeK QG Qbav Qgi Qhv Qfb Qd5 QaF QbR QQ QbF Qbd Qb9 Qcp QN Q8S Qa3 QiA Qae QAk QfJ Qnn QcKa Qov.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.
Local Opaque Yxl YcP.
  Definition Yoa(s:S) (frames:list(word 64*word 64))b len:=exists p r,List.In(p,r)frames/\YcK s p b len.
Lemma YiMp s ev rec tail:YaI s ev rec tail ->YOs s(Yoa s((ev,rec)::tail)).
Proof.
intros(E&R&Chain)e top rest(E' &R' &Other).
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Ymq s ev rec _ Chain _ Other)as Eq;injection Eq as<-.
intros p r I b len Item;exists p,r;auto.
Qed.
Lemma YiMq(s t:S)ev rec tail root stack:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ya6 t ev rec ->Yd9 s t ev rec ->YaI t ev rec tail.
Proof.
intros(_&_&Chain)N(E&R&_)Obs.
exact(conj E(conj R(Yqp s t ev rec _ _ Chain(proj1(YqF _ _ _ _ _ N))Obs))).
Qed.
Theorem YiMr input ctxt s0 k(a out:S)root stack ev rec tail(op:word 8)l bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ye5 a op ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YaI a ev rec tail ->YuH a ->YfX bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first out((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Yi1Q input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call(conj(YiMp a ev rec tail Chain)Ord))as(Xu&Obs&Back&_).
pose proof(YiMq a out ev rec tail root stack Chain N(proj1(proj1 Xu))Obs)as Cu.
destruct(YGE a out ev rec hp op Price Fetch M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&K&W).
pose proof(YgJW a out ev rec op M Fe(proj1 Sx)Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiMo a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _(J Qm4.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
- constructor;[exact Hp|unfold Yn;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End QwJ.
Module Qgw.
Import Qj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Q8L Qat Qgi Qkh Qhv Qd5 QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QaG Qah Qcs QaE Qbr QaR QQ QaI QbF Qb8 Qac Qh3 QCZ Qai QaA Qb9 QpS Qlk QJ Qab Qaj Qq2 QcKa Qpg Q6n Qov QlL QJx Qgz QwJ Qb4 QY QN QG Qap Qa3.
Import QhE Qp1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition Yip(x:state 64 F) :=forall ev rec tail,YaI x ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first x((ev,rec)::tail).
Definition YrW(x:state 64 F) :=Yvh start x/\Ys2 x msg/\YsS x bs tx msg fence first/\YuH x/\ Yip x.
End Protected.
  Lemma YiMs(start x a u y:S)root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->nested_frames root stack((ev,rec)::tail) ->spill_chain x ev rec((ev,rec)::tail) ->launch_chain start x root rec stack ->xinv ev rec tail l u ->Yd9 a u ev rec ->YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) ->Yip bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(Ygw u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:Yd9 x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey&Cy&_).
destruct(YWY start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp&_).
intros e r rest(E' &R' &C').
unfold YE in Ey;rewrite Ey in E';injection E' as<-;rewrite Cy in R';injection R' as<-.
pose proof(Ymq y ev rec _ Sp _ C')as Eq;injection Eq as<-.
exact(YgL bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.
Theorem YiMt input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->Ye5 a op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->Yip bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After(Full&Old&Owned&Order&Store).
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
pose proof(YiMr input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first D Site Price Fetch Ma Nest Xa Call Before After Ra Ca(YEW x a Entry Order) (YgL bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)))as Su.
destruct(YBY x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEW x a Entry Order)as Ord.
pose proof(fun Q=>Yi1Q input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step(Yi1J msg)(conj(Yzm x a msg Entry Old)Ord))as(Xu&Obs&_).
exact(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Time Nest Spill Launch Xu Obs Su).
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YrW start bs pl rows n bo arr tx log buf msg fence first.
Definition YiMu(Live:S->Prop):=forall x,live_history Live head x ->Yan Yaq x=true ->lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition YiMv(Live:S->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x -> (YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u -> ~Ye5 a op ->Yip bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem YYE input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YiMu start head lower bs tx msg fence first Live ->YiMv start head lower bs pl rows n bo arr tx log buf msg fence first Live ->forall z,live_history Live head z ->Yan Yaq z=true ->lower<=clock z ->Yip bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb8.Ye8 x Enabled)as(w&Guard&NZ&Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full&Stack&Owner&Order).
assert(Old:YrW start bs pl rows n bo arr tx log buf msg fence first x)by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous(Ly On)Old)as(Clean&Other).
destruct(classic(YbE(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(YlL _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
destruct(classic(Ye5 a op))as[Price|Rest].
+exact(YiMt input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Price Fetch Call Before After Old).
+exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.
Theorem YiMw input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YiMu start head lower bs tx msg fence first Live ->YiMv start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiLK start head lower bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(YiMn start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(YYE input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D At Before After Seed Packets Steps z History On Time).
Qed.
Theorem YiMx input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->cut<=clock head+1 ->Yn2 head ->Y4m head ->YIT head -> (Yn2(Yc8 head) ->YIT head ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head) ((ev,rec)::tail)) ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(YfDi start(Yc8 head)Root(Ydys input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(Yi1B head msg Root Seed)|]].
2:{ split;[|exact(conj(Yi1D head Root Seed)Head)].
destruct Bank as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Head ev rec tail(conj E(conj Cur Spill)))as((ws&item&_&_&_&Tables) &_).
exact(Yi1R head bs tx msg fence first _ Root Seed Tables). }
refine(YfQk start(Yc8 head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YE in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qgw.
Module Qo5.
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
Import alignment.
Import SourceSemantics.
Import extra.
Import Qat Qjj QaL QnA Qar Qau Qa7.
Open Scope N_scope.
  Definition YoX(hp:word 64)item post:=forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->forall c k,YV post c k ->YU b len c k.
Lemma YJa {F}(s:state 64 F)hp r c k:Ybj s hp r ->YV r c k ->w2n(Yq r)<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YRL s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIS,Yth in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yc9,Qau.table_stride in*;nia.
Qed.
End Qo5.
Module QcSU.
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
Import Parameters.
Import QaC Qmq QcC Qoh Qb4m Qb3 Qt4 QbbP Qat QZ QdQ Qag QQ QeG Qo5 Qgz QN Qar Qau QnX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiMy {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->evaluate(epilogue_call,x)=(None,y) ->YkO x y ->YJK x y log ->Ycc x y bs tx msg fence first ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->Ykj y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ exists ws item,Yaz x ws item/\Yaz y ws item.
Proof.
intros M Before Low Run(_&_&Dom&Mono)Pass Preserve((ws&item&Gaps&Placed&Live&Rt) &_&_&address&lo&prior&Lower&Rx&Floor&Gap).
pose proof Rt as(_&_&_&_&_&_&_&BT&_).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early/\len=span) \/Yop ws item b len ->forall a,YA b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(YJa x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+left;lia.
+destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:Yaz y ws item).
{ pose proof Next as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(YiR x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(YrD x y ws bs l u(Yq item)Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcSU.
Module QcSV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import QcC Qoh Qag Ql3 QRa QQ Qxw Qab QeG Qn6 QN Qds Qae Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiMz {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->evaluate(YoN,s)=(None,t) ->Yl last=Yl t ->Ykj s bs pl rows n bo arr tx log builder msg fence first ->Ykj last bs pl rows n bo arr tx log builder msg fence first/\ Ycc s last bs tx msg fence first/\ exists ws item,Yaz s ws item/\Yaz last ws item.
Proof.
intros M Run E(ws&item&Gap&Placed&Live&Tables).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YNJ s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k YmO \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yap k(fun _=>false)_(YoN,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoN=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal(@be 64 F)E)B).
pose proof Live as(h&H&A&Cap&Low&Cache).
assert(Ptr:Yn last h)by(unfold Yn;rewrite Key by(cbn;tauto);exact H).
assert(New:Yaz last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(YzS s last h h ws item Cache(N.le_refl _)Dom Byte(Key _(or_intror eq_refl))_).
intros;now rewrite Mem. }
assert(Pass:Ycc s last bs tx msg fence first).
{ intros owns RT.
refine(YF7 s last bs tx msg fence first h h _ RT H Ptr A(conj(N.le_refl _)Cap) (Key(strlit "bs")ltac:(cbn;tauto)) (Key(strlit "ts")ltac:(cbn;tauto))Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo&hi&L&Forest).
destruct Cache as(_& (_&Slot) &_&Older&_).
exists lo,hi;split;[exact L|].
refine(YrD s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End QcSV.
Module QcSW.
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
Import QfR Qb3 Qt4 Qat Qdw QUM QAx Qa5 Qbr QaR QQ QaI QJ Qab Qb9A QhE Qgw Qgz Qn6 QN Qcu QdQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiN0 {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->YbV bs tx log bo arr floor ->Yaw x ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(QdQ.epilogue_call,x)=(None,ep) ->Yaw ep/\YkO x ep/\Ycc x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(YeXo x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(conj(Ycb x ep Eq Links)(conj(Ynk x ep Eq) (Ya3 x ep _ _ _ _ _ Eq))). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YME e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycb x e Fe Links)Bounds(YeXi x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&End&High&Move&_).
split;[exact(Ycb last ep Fl End)|].
split.
- exact(Yps x e ep(Ynk x e Fe)(Yps e last ep High(Ynk last ep Fl))).
- exact(Yfa x e ep _ _ _ _ _(Ya3 x e _ _ _ _ _ Fe) (Yfa e last ep _ _ _ _ _ Move(Ya3 last ep _ _ _ _ _ Fl))).
Qed.
End QcSW.
Module QcSX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qb8h QXO Qbk QYd QbW Qat QlK QeJ Q5K Qde QZ QT QU QbS Qaa QcJ Qb4l QQ QAt QbC QcF QcGy Qb8s Qb3k QpU QaL Qar Qau Qg0 QaT Qae Qa7 QbA Qa0 QcI Qb4B.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YiN1(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf0T s dst key ->Yj s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaR t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf0W s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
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
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf0U s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YerA s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&_&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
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
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf0o s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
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
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
Lemma YiN2 {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (owns:word 64->N->Prop)tab key rv: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped en ->YbB en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) -> (exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) ->undo_key en tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists old,Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YbB fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init(off&I&Slot)Undo T K[Delete|(old&V&Put)];destruct(YYl off I)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
- destruct(Yhnu en fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns spec tab rv(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init)Tin Mut Slot M T Delete)as(G&C&_);[|exact(conj G C)].
intros _ hp row H((_&Field) &_)Ready.
exact(proj2(proj1(Yf0S en tab key hp row Undo H ltac:(congruence)Ready))).
- exact(proj1(proj2(YiN1 false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns Cover M Init Tin Mut(Yf0V en tab key Undo)Slot T K V Put))).
Qed.
End QcSX.
Module QcSY.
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
Import QaC QfR Qb4m Qt4 QXO Qat QZ QU QDz Qy9 QwT Qm4 Qey QQ Qb4h Qab QOn QN Qau Qae Qcu QT Qb3 QaE Qb98 QcSX QcF QjV QbS Qbs Qxr Qj2 QaT Qb4i.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>YbB x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>Ym1 x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).
Definition YiN3(w:state 64 F)prior:=forall count en fin tab key old rv items r,FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ygm prior tab ->YuZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->List.In r items ->Yq r=tab ->undo_key en tab key ->mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->Cat fin.
Theorem YiN4(w u:state 64 F)address prior wv:let builder:=BuilderKeyBuffer buf in(forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped w ->Yaw w ->Reg w ->Yr8 w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->YiN3 w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(YapM w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJ6(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YhA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YhA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YS2(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YDQ w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yq q));unfold sourceBase in Low;lia. }
pose proof(Yf16 w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(ExtEn:YuZ en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yn in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(YrP en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(YerD w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(Yhp w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h Mw Init(Cover _ _(or_intror(conj eq_refl eq_refl)))Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(Ygs fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone&Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_&Ev)|(_&Ev&Value)];[now left|right;split;[|exact Ev]].
unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
destruct Which as[Slot|(Registered&_)].
- refine(YiN2 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r&Ir&E).
split.
+pose proof(Yf1d w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(Ya3 u fin bs tx msg fence first(eq_sym FrU)owns(proj1(proj2(Move Mw Links LiveW Guard Nz B))owns(proj1 Init))).
+exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.
Import Qb9A QAx QUM Qdw QdM QjZ.
Theorem YiN5(en last:state 64 F)address prior:let builder:=BuilderKeyBuffer buf in(forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped en ->Yaw en ->YbV bs tx log bo arr floor ->Yr8 en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->witer journal_guard journal_body en last ->Reg en -> (forall w,witer journal_guard journal_body en w ->Yr8 w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YiN3 w prior) ->Reg last.
Proof.
intros builder Cover Room M Links Bounds(rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W Init Inner.
pose proof Bounds as(Before&After&Bo&Arr&_).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&RegBounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:YsM en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(YME en w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live0 Wi)as(Mw&Lw&_).
pose proof(Yer5 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(YiN4 w u address prior wv Cover Room Mw Lw IH Live Guard Nz B(Inner w Wi Live)).
Qed.
Import QdQ Qgz QfR.
Definition YiN6(a ep:state 64 F) :=forall e last,Yl e=Yl a ->Yl ep=Yl last ->witer journal_guard journal_body e last ->exists address prior,Yr8 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall w,witer journal_guard journal_body e w ->Yr8 w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YiN3 w prior.
Theorem YiN7(a ep:state 64 F)frames: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped a ->Yaw a ->YbV bs tx log bo arr floor ->YfX bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->YiN6 a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(YeXo a ep(proj1 Ma)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(Ygs a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address&prior&Live&Steps).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
apply(Ygs last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(YiN5 e last address prior Cover Room Me(Ycb a e Fe Links)Bounds Live W(Ygs a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init)Steps).
Qed.
End Journal.
End QcSY.
Module QcSZ.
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
Import Qdr QaC QeY QXO QbW Qat Qks Qie QT Qa2 QU Qeh QDz Qy9 Qj2 Qxr Qm4 QQ QAt QbL0 Qab QcSY Qb91 Qb92 QSs QcF Qmk QrW QjZ QaQ QN Qar Qau Qae Qa7 QeJ Qok QIg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
    Definition YiN8 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling:=YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcI parts records zones packet bytes/\ Y63 s hp dir parts records zones ceiling).
Theorem YiN9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in mapped s ->YZ s bs tx msg fence first base ->YiN8 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->Yf1L s t bs tx base -> (forall hp parts records zones index,Yn s hp ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq index)) ->YaC s hp index ->YcV s hp dir parts records zones ->Y63 s hp dir parts records zones ceiling ->forall b len,YeE s hp dir parts records zones b len \/YV index b len ->forall x,YA b len x ->memory t x=memory s x) ->Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M(h&os&fs&ws&Lay)Cat Dom Byte Accounts Index Peer Keep.
refine(YfoY s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe(Protected&Reads).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bo&To&_&Group&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Ywf s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Ywf s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx(YBZ s hp base _ _(fun r I=>in_or_app _ _ _(or_introl I))Group))as(top&Pt&Grow&Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply Y5a|split]].
- refine(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Accounts _).
intros b len Seg;exact(Keep b len(or_introl Seg)).
- split;[|exact Protected].
intros b len x[(-> & ->)|[(-> & ->)|(r& [->|I] &Seg)]]Within.
+apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+exact(Keep b len(or_intror Seg)x Within).
+exact(Words b len x(or_intror(ex_intro _ r(conj I Seg)))Within).
Qed.
Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>YbB x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Definition YiNA(w:state 64 F)prior:=forall count en fin tab key old rv items r,FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ygm prior tab ->YuZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->List.In r items ->Yq r=tab ->undo_key en tab key ->mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YiN8 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tab).
Theorem YiNB w prior: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YiNA w prior ->YiN3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(Yet en bs tx msg fence first _ owns(proj1 Init)Cover)as R.
pose proof R as(h&os&fs&ws&Lay).
pose proof Lay as(H&Al&Lim&_).
destruct(YDQ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items r Ext I h os fs ws Lay)as(Ready&_).
assert(Arg:Ya en(strlit "t")(Yq r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=Yaf false ->FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_&Put)].
- exact(YbP k _(YbL k 10)(Yh guestFn_htab_del)ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Del).
- exact(YbP k _(YbL k 10)(Yh guestFn_htab_set)ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Put). }
assert(Inv:memaddrs fin=memaddrs en/\be fin=be en).
{ destruct Run as[Ev|(_&Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_);auto. }
refine(YiN9 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded(proj1 Inv)(proj2 Inv)(Names _(or_introl eq_refl))(Names _(or_intror eq_refl))_ _).
- destruct Run as[Del|(V&Put)].
+refine(Yf1P en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_intror eq_refl)_ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+refine(Yf1P en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_introl eq_refl)_ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir(Pieces&Index)b len Part x Cell.
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Gap:Yau(fun d k=>YeE en hp dir parts records zones d k \/YV index d k)r).
{ intros d k c size P Target;left.
pose proof(YnM en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with(w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V&Put)].
+apply(Ywu en fin r hp rv Ready(proj1 M)Arg Del).
intros(c&size&Target&Within).
pose proof(Gap b len c size Part Target);unfold YU in*;unfold YA in*;lia.
+assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(YnP en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L&W&Wide&Content);exact(YhH _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low&Width&Bound).
exact(Yk7 en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound(proj1(YfH _ r)Gap b len Part)Cell).
Qed.
Definition YiNC(a ep:state 64 F) :=forall e last,Yl e=Yl a ->Yl ep=Yl last ->witer journal_guard journal_body e last ->exists address prior,Yr8 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall w,witer journal_guard journal_body e w ->Yr8 w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YiNA w prior.
Lemma YiND a ep: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YiNC a ep ->YiN6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address&prior&Seed&Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(YiNB w prior Cover(Steps w Prefix Live)).
Qed.
End Journal.
End QcSZ.
Module QcSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qb4m Qb99 Qb8h QZ QT Qy9 QwT Qb4h QIg Qcu.
Open Scope N_scope.
Import alignment.
Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:Yr8 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YS2(w2n tx)prior ->Yaw x ->w2n b+len<=w2n tx ->YerC x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&Rt&_).
pose proof Rt as(top&os&fs&ws&_&_&_&BT&_&_&_&_&Bs&Ts&_).
assert(Above:forall i tab,w2n i<w2n count ->Yj x(YhA log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Field:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(YYl off I)as(spec&Tin&_&Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:YerC x log bs 80).
{ refine(Yf1g x bs pl rows n bo arr tx log address builder msg fence first(w2n tx) (YS bs pl rows n bo arr tx log builder fence first)bs 80(ex_intro _ prior(conj Live Floor))Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as<-;left.
pose proof(Above i _ Lt T);pose proof(YnM x h r c k Ready Seg);lia. }
destruct Base as(hp&allrows&rn&H&Al&Lim&N&Gr&_&Targets&_).
rewrite Name in N;injection N as<-.
set(P:=fun tab=>exists i,w2n i<w2n count/\Yj x(YhA log i)0=Word tab).
destruct(Yf1e P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&i&Lt&T).
destruct(proj1 Gr r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|Log]Seg.
*left;pose proof(Above i _ Lt T);pose proof(YnM x hp r c k R Seg);lia.
*exact(Apart d l c k(or_intror Log)Seg).
+intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End QcSa.
Module QcSb.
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
Import QfR QbW Qat Qa2 Qdw Qeh Qy9 Qj2 Qm4 QQ Qb4h Qab Qfo QcSZ QcSa Qb9A QjZ QN Qae Qa7 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,Yrw s dir(w2n tx)parts records zones index.
Lemma YiNE e w address prior:mapped e ->Yaw e ->YbV bs tx log bo arr floor ->Yr8 e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2(w2n tx)prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor(parts&records&zones&index&Seed)W.
destruct(YME e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YVQ e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&Dom&Mono) &_&Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=Yaf false ->FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(YME e x bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YVQ e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path)as(Mx&_).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(YbP k _(YbL k 10)journal_body ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x)u _(proj1 Mx)B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))IH). }
pose proof Seed as(hp&Dir& (Pieces&Idx) &Name&Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_&_&_&_&_&_& (p&_&_&_&Ptr&_&Limit&_) &_).
assert(E:p=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top&Pt&Grow&_).
exists parts,records,zones,index.
refine(YOf e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte(Keys _(or_introl eq_refl))(Keys _(or_intror eq_refl))_).
intros b len Part.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(YnP _ _ _ _ _ _ Dir b len P)as(L&Size&End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L&Width&Wide&Content).
destruct(YhH _ _ _ _ _ _ Content L Wide b len S)as(U&Size&End).
exact(conj U(conj Size(conj End(Idx index Name(conj L(conj Width(conj Wide Content)))b len S)))). }
destruct Fit as(L&Size&End&Before).
refine(proj2(Pass b len(fun _=>False)L Size _(journal_before_transaction e bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;exact End.
Qed.
Lemma frozen_same(a e:state 64 F):mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->FLOOKUP(globals e)(Yaf false)=FLOOKUP(globals a)(Yaf false) ->Frozen e.
Proof.
intros M(parts&records&zones&index&Seed)Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp& (H&_) &_).
assert(He:Yn e hp)by(unfold Yn;now rewrite Ptr).
exists parts,records,zones,index.
refine(YOf a e dir _ _ _ _ _ hp hp Seed M H He(N.le_refl _)Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.
Theorem YiNF(a ep:state 64 F)address:mapped a ->Yaw a ->YbV bs tx log bo arr floor ->Yj7 a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->Ym1 a bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->YzB a dir(w2n tx) ->YiNC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds(prior&State&TxFloor)Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp&p&r&z&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_).
destruct Limit as(top&parts&records&zones&Dir&Reads).
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(YJ6 a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)_ _ _);rewrite(f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(Ycb a e Fe Links)as L.
pose proof(YiNE e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(YME e w bs pl rows n bo arr tx log buf address msg fence first floor M L Bounds(YVQ e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path))as Mw.
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _ _);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts&records&zones&index&Found).
exact(YhZL en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tx) (w2n tab) (proj2 Init) (YhZM en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End QcSb.
Module QYX.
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
Import Qdr Qat QT Qeh Qab QcSY QSs QcF QjZ QaQ QN Qar Qau Qae Qa7 QIg Qfo QbM Qeo Qno Qad QkZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma YiNG:YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->YzB s dir(w2n tx) ->YbD s msg ->w2n arr+128<=floor ->exists hp parts records zones index,let read:=fun b len=>YeE s hp dir parts records zones b len \/YV index b len in Yn s hp/\w2n hp<=w2n Yy/\ Yrw s dir(w2n tx)parts records zones index/\ YZ s bs tx msg fence first(fun b len=>owns b len \/read b len) /\ forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.
Proof.
intros(Rt&Reg)Limit(Aa&Ak)Low.
destruct(YhZL s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Reg Limit(N.le_refl _))as(hp&parts&records&zones&old&fresh&index&Hp&Dir&Block&Tx&Rows&_&Safe&Name&_&Start&Ready&Apart&_&_&Floor&_&_& (_&Reads) &_).
destruct Rt as(h&os&fs&ws&H&Al&Max&BT&TF&FM&MF&FH&B&T&Bo&To&Warm&Group&ND&Bounds).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(Ywf s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Ywf s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>YeE s hp dir parts records zones b len \/YV index b len).
pose proof Dir as(_&_&_&_&_&Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx).
{ intros b len[P|I];split.
- exact(N.le_trans _ _ _ Low(Yvq s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(Ydn s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj(ex_intro _ hp(conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|Piece]Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+destruct Piece as[P|Idx].
*destruct(Safe r Peer c k Seg)as(Cover&Records&Zones).
exact(YCL s hp dir parts records zones c k Lists Cover Records Zones b len P).
*destruct(Apart c k b len(or_intror(or_intror(ex_intro _ r(conj Peer Seg))))Idx);unfold YU;auto.
+pose proof(YB4 s msg ws Warm Aa Ak r Hot).
pose proof(YnM s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len[Owner|[P|I]].
+exact(Bounds b len Owner).
+exact(YnP s hp dir parts records zones Dir b len P).
+destruct Ready as(Base&_&Wide&Table);exact(YhH _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.
Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition Y6e(x:state 64 F):=exists hp parts records zones index,let read:=fun b len=>YeE x hp dir parts records zones b len \/YV index b len in Yn x hp/\w2n hp<=w2n Yy/\ Yrw x dir(w2n tx)parts records zones index/\ YZ x bs tx msg fence first read/\ forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.
  End Carried.
End QYX.
Module Qk9.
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
Import Qdr QeY QbW Qat QT Qeh QQ Qab QcSY QcF QjZ QaQ QN Qar Qau Qae Qa7 Qok Qfo QkZ Qcv Qcy QlA QYX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition Yfv(s:state 64 F):=exists hp parts records zones index,Yn s hp/\ Yrw s dir ceiling parts records zones index/\ forall b len,YeE s hp dir parts records zones b len \/YV index b len ->owns b len/\lo<=w2n b/\w2n b+len<=ceiling.
Lemma Y7e s:Yfv s ->YzB s dir ceiling.
Proof.
intros(hp&parts&records&zones&index&H&Seed&_).
exact(YhZM s dir ceiling parts records zones index Seed).
Qed.
Lemma Yow s t:Yl t=Yl s ->Yfv s ->Yfv t.
Proof.
intros E(hp&parts&records&zones&index&H& (h&Dir&Reads&Name&Ready) &Sub).
exists hp,parts,records,zones,index.
split;[change(Yn(Yl t)hp);now rewrite E|split].
- exists h;split;[exact(YuO s t h dir parts records zones E Dir)|].
change(Y63(Yl t)h dir parts records zones ceiling/\ FLOOKUP(globals(Yl t))(Yaf false)=Some(ValWord(Yq index)) /\ YaC(Yl t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(YeE(Yl s)hp dir parts records zones b len \/YV index b len).
now rewrite<-E.
Qed.
Lemma covered_step(s t:state 64 F)hp top parts records zones index:Yfv s ->Yrw s dir ceiling parts records zones index ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall b len,YeE s hp dir parts records zones b len \/YV index b len ->forall a,YA b len a ->memory t a=memory s a) ->Yfv t.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span) (n&Dir&Reads&Name&Ready)M H P Grow Dom Byte A I Keep.
assert(U:forall u,Yn s u ->u=hp)by(intros u Hu;unfold Yn in Hu,H;rewrite H in Hu;now injection Hu).
pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;pose proof(U n(proj1 Dir))as ->.
assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhZJ s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,YeE s hp dir ps common zs b len ->YeE s hp dir ps rs zs b len/\YeE s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(YwD s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:Yrw s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,YeE s hp dir ps common zs b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(YOf s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len[Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len[Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(YwD s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.
Lemma YiNH {F}(s:state 64 F)bs arr tx msg fence first dir owns:YZ s bs tx msg fence first owns ->Yfv dir(w2n arr+128) (w2n tx)owns s ->Y6e bs arr tx msg fence first dir s.
Proof.
intros R(hp&parts&records&zones&index&H&Frozen&Span).
pose proof R as(h&_&_&_&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj(Yet s bs tx msg fence first _ _ R _)_)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End Qk9.
Module QcSc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOe QaI Qai QZ QJ QG Qaj QQ QN QT Qac Qfp QbJ Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfx Qdj QaG QBb QbQY QbQZ.
Import QY QbQa QbIp QbMF Q6C Qcc Qbn QSk QSM Qxe SiteTracker QbOe.
Theorem YiNI input ctxt s0 k prep depth entry lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg34 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya0 depth ->Yx depth=Yx prep ->reached Ya0 depth Ycy entry ->YfhO entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(Yg35 start prep(proj1 M)At)as(o&ls&rt&ev&t&arg&Ro&Enter&Run&Eq&_).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(Y1K input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(Active:YE prep ev)by(rewrite Eq;exact Ev).
destruct(Yd7O input ctxt s0 k prep ev lower D U P At Time Active)as(msg&Message&_).
assert(ActiveDepth:YE depth ev)by(unfold YE;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:Yj depth ev 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yf9Z depth entry ev msg Md ActiveDepth Cells Link Visit)as(te&cnt&Env&Count&Pos).
pose proof(Yg36 input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(YfzA depth entry ev msg Md ActiveDepth(Ycm depth ev 112 Md Fr ltac:(lia)eq_refl)Link Visit Words)as Seed.
exact(Yfs1 input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End QcSc.
Module QcSd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbLP QbMD QbMA QbLN QSM QbMt QbMr QbIn Qxe QbLO QbLL QaC QhH Qat QJ SiteTracker Qch QT QN QU.
Open Scope N_scope.
  Definition YiNJ {F}(en:state 64 F):=forall gate g u,lreach Ycy en Yj5 gate ->reached Yj5 gate(bodyof g)u -> (In g YfpN \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Lemma YiNK {F}(en:state 64 F):code en=Yi ->YiNJ en ->YfrP en/\Yftr en/\Yftn en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&_).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YfpL;exact Layout.
+intros u hp a b At Ptr Pair.
rewrite<-Yfp6 in At.
destruct(Cats gate(strlit "get_code")u Pre At(or_intror eq_refl))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&Regions).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YfrG;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+intros g u I At.
destruct(YfpU en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate&Pre&Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&_).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+intros u At;destruct(YfpU en u _ C At(or_intror eq_refl))as(gate&Pre&Sub).
rewrite<-Yfp6 in Sub.
destruct(Cats gate(strlit "get_code")u Pre Sub(or_intror eq_refl))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&Regions).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.
Import QbJ4.
Import finite_map.
End QcSd.
Module QcSe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe QOa Qae Qad Qnr QG QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QN QT.
Import extra.
Import QGV QbIn Qlf Qau Qa7 QbJB Qdu Qab QFK QpX QZ Qhl QbIg Qnr QaL QcK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI QZ QJ QG QN QT Qfp QbJ Qae Qad QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfx.
Import Qxe SiteTracker Qaq.
Import QaX QBb QbLO Qch QaC Qat.
Import QbM9 QbMB QSM QbIn.
Local Opaque evaluate Yi guestAst.
  Definition YiNL {F}(lower:N):Yfr6 F:=fun s written claim=>lower<=clock s ->YfrJ s written ->claim.
    Definition YiNM {F}(lower:N)(en:state 64 F):=forall gate g u,lreach Ycy en Yj5 gate ->reached Yj5 gate(bodyof g)u ->lower<=clock u -> (In g YfpN \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition YiNN {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,reached Ycy en site u ->YN site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in lower<=clock e ->exists hp child warm,Yn e hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yq warm) /\ Ybj e hp warm/\ (forall gate written second a d,lreach Ycy en Yj5 gate ->lreach Yj5 gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yd1 u hp(YtC Ym7 written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yau(YV row)warm).
  End QcSe.
Module QcSf.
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
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import Qxe Qnr QG QeN QE7 Q7X QbJB Qdu QFK QpX Qan Qcy Qfq QaP QbW Qbi Qdr QjV Qb4H QHn QkQ QGV QdC QbM Qa7 Qar Qlf QU Qae QOa QQ QiQ QaU Q6q QT QN QbA Qbh QaT Qa0 Qke Qaq Qav SiteTracker Qac QY QJ QcF Qiq QaE Qat Qaa QaC QZ QbS QdZ QaQ Qbs Qdw QbLe Q61 QbLy Q28 QaS Qm1 QJj Q2C Q57 Q7z Qgg Qau Qcv QbLd Qab QbLL QbLz QbM0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation YsP:=(Yh guestFn_set_code).
Definition YiNO {F}(s:state 64 F)(dst:word 64):=exists hp row,Yn s hp/\Yq row=dst/\YaC s hp row.
Lemma YiNP {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:YZ s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->owns log YP ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->YiNO s dst ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t h log ->YemM t spec dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field(h1&row&H1&Addr1&Rdy)Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as<-.
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(q=row)by(apply(Ya8 s hp hp q row Rq(YaQ s hp row Rdy));congruence).
subst q.
assert(After:YaC t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(YcF _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YU in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(item=row)by(apply(Ya8 t top top item row Item(YaQ t top row After));congruence).
subst item;exact After.
Qed.
Theorem YiNQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbC s log ->YbV bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->YiNO s dst ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(publish,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Y0e publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yep4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:YemM en spec dst).
{ exact(YiNP s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(Yeol false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns Base(path_mapped _ _ _ _ Ms Visit)Ren Member Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Ygs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition YiNR {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yn en hp ->Yd1 en hp(YtC Ym7 written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ YiNO en dst/\Yca 32 owns key/\ (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ YbC en log/\YbV bs tx log bo arr floor/\w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem YiNS {F}(en t:state 64 F)written second tx tab key val rv:mapped en ->w2n written<=w2n second ->YiQ en written second ->YiNR en written second tx tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->Yj en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->YiQ t written second.
Proof.
intros M Order(hp&a&d&H&A&Cap&Group)Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&R&Linked&Owned&Included&Names&Bounds&Before&Cover).
destruct(YiNQ en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot Linked Owned Tab Key Val R Run)as((Final&_) &Keep).
destruct publish_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaK(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YNG _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(YxZ en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b&len&O&L&U).
apply(Keep b len cell O);destruct In as(Lo&Hi).
- unfold YA;lia.
- pose proof(proj1(Ydn en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yq]in Low;lia.
Qed.
Theorem YiNT {F}(en t:state 64 F)written second tx ptr n hash rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "h")hash ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n -> (forall x tab,reached Yjc en publish x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->YiNR x written second tx tab hash) -> (forall x,reached Yjc en(Yh guestFn_get_account)x ->Yfp3(Yh guestFn_get_account)x written second) -> (forall x,reached Yjc en(Yh guestFn_modify_state_commit)x ->YfqA x written second) ->YiQ en written second ->evaluate(Yjc,en)=(Some(panSem.Return rv),t) ->YiQ t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(Yfqd en(fun v=>YiQ v written second)tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(YiQ(Yl x)written second ->YiQ(Yl y)written second);now rewrite E.
- intros x(h&a&d&H&A&Cap&_);eauto.
- intros x y h top _ Fr _ Live.
exact(Yvn x y written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr) (table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr) (table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(YiNS x y written second tx tab hash desc v(path_mapped _ _ _ _ M Visit)Order Live(Pub x tab Visit K Slot)Tab K V Slot Ev).
- intros b x y v[->| ->]Visit _ Live Ev.
+exact(YfqC x y written second v(path_mapped _ _ _ _ M Visit) (eq_trans(YQC _ _ _ _ Visit)Base)Order Live(Get x Visit)Ev).
+exact(YfqB x y written second v(path_mapped _ _ _ _ M Visit)Order Live(Commit x Visit)Ev).
Qed.
Theorem YiNU {F}(start en t:state 64 F)written second tx ptr n r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YsP en ->w2n YG<=w2n written ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n -> (forall u x tab hash,reached YsP en Yjc u ->Ya u(strlit "h")hash ->reached Yjc u(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->YiNR x written second tx tab hash) -> (forall x,reached YsP en(Yh guestFn_get_account)x ->Yfp3(Yh guestFn_get_account)x written second) -> (forall x,reached YsP en(Yh guestFn_modify_state_commit)x ->YfqA x written second) ->YiQ en written second ->evaluate(YsP,en)=(r,t) ->Yah r ->YiQ t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp&a&d&H&A&Cap&G).
destruct(Yfqh en t hp n _ _ _ rv Me H Cap Len(Yfqk start en M Base Visit)Run)as(u&fin&At&Hash&Narg&Names&Ptr&Room&Keys&Dom&Byte&Mem&Rest&Back).
assert(Live:YiQ u written second).
{ refine(Yvn en u written second hp _ Pair H Ptr(Yl7 _ _)ltac:(lia)Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(YiQ(Yl t)written second);rewrite Back.
refine(YiNT u fin written second tx ptr n hp rv(path_mapped _ _ _ _ Me At) (eq_trans(YQC _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))Base)Order _ Hash _ Narg _ _ _ Live Rest).
+rewrite Keys;[exact Ts|cbn;tauto].
+unfold Ya;rewrite Names by discriminate;exact Code.
+intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+intros x V;exact(Get _(reached_trans _ _ _ _ _ _ At V)).
+intros x V;exact(Commit _(reached_trans _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(YsP,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaS _ _(proj1 code_avoids_evm)YsP en _ _(proj1 Me)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QcSf.
Module QcSg.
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
Import words.
Import QeN QE7 Q7X Qlf Qau Qa7 QbJB QbJE Qdu Qab Qvy QFK QpX Qhl QbIg Qnr QcK QaQ QaI QZ QJ QG Qaj QN QT Qfp QbJ QU Qfx Qdj Qxe SiteTracker Qaq QaX QBb QbLO QbLL QbIr QaE Qat Q2g QcSd QbJo QSM QbIn QbM9 QbMB QbLd QJj QcSe QcSf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiNV {F}(guard:Yfr6 F)(query:Yfr1 F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ (forall v x tab hash,reached b e Yjc v ->Ya v(strlit "h")hash ->reached Yjc v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->guard x written(YiNR x written second tx tab hash)) /\ (forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(YfqA x written second)).
Definition YiNW {F}(guard:Yfr6 F)(lookup:Yfr2 F)(query:Yfr1 F)(en:state 64 F):=forall gate written second,lreach Ycy en Yj5 gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfip f=true ->YpT f=false ->YN site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yj5 gate site xs written second else if bool_decide(f=strlit "htab_set")then True else if bool_decide(f=strlit "recover_authority")then True else if account_query f then Yfr3 query Yj5 gate site f xs written second else if bool_decide(f=strlit "increment_nonce")then Yfr8 guard query Yj5 gate site xs written second else YiNV guard query Yj5 gate site xs written second.
Definition YiNX {F}:=YiNW(@YfrK F) (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiNY {F}(lower:N):=YiNW(@YiNL F lower) (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiNZ {F}(lower:N)(entry:state 64 F):=YiNM lower entry/\YiNY lower entry/\ (forall u,reached Ycy entry(YMt false)u ->lower<=clock u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall u,reached Ycy entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y29 u) /\YiNN lower entry.
Definition YiNa {F}(start:state 64 F)lower:=forall prep depth entry,reached QG.entry_call start preparation prep ->reached preparation prep Ya0 depth ->Yx depth=Yx prep ->reached Ya0 depth Ycy entry ->YiNZ lower entry.
Lemma YiNb {F}(g h:Yfr6 F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->YiNW g(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en ->YiNW h(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+intros x X;exact(Map x written _(C x X)).
Qed.
  Theorem YiNc {F}(entry:state 64 F):YiNZ 0 entry ->YiNJ entry/\YiNX entry/\ (forall u,reached Ycy entry(YMt false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall u,reached Ycy entry(Yh guestFn_destroy_storage)u ->Y29 u) /\Yfkj entry.
Proof.
intros(R&G&J&Dt&Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(YiNb _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QcSg.
Module QcSh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe QOa Qbf Qnr QG QY Qaf QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB Qgk Qdu Qab QbJG QFK QpX QdC QbJh Qoo QaU QCb QbLL.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q QbJM QbM3.
Import QbM5 QbLX QbLb Qyp QbK QBp Qas.
Import QbM8.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f&&Ye9 Yl5(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiNd {F}(start parent gate x z:state 64 F)written second tab q f xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->lreach Ycy parent Yj5 gate ->Ya gate(strlit "written")written ->w2n written<=w2n second -> (tab=written \/tab=second) ->List.In f prefix_accounts ->lreach Yj5 gate q x ->YN q f xs ->QJ.entry_call x f xs b ls rt ->YiQ x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yah o -> (forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy parent YwC v ->Y7 v) ->Yfr0 gate written second ->YiQ z written second/\YxV z tab=YxV x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q&Checked).
pose proof(Yaa _ _ _ _ At)as P.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ ToX)Ent)as Id.
pose proof(YTA _ _ _ _ _ _ _ _ _ P Here Ent _ _(reached_root _ _))as V.
pose proof(Yfq4 start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite<-Id in Checked.
exact(Yfqv _(set_locals ls(dec_clock x))z written second tab 5 o(path_mapped _ _ _ _ M ToX) (eq_trans(YQC _ _ _ _ ToX)Base)Order Which Checked Layout(YZU x _ written second Order eq_refl eq_refl eq_refl Pair)E Good).
Qed.
Theorem YiNe {F}(gate x z:state 64 F)written second q xs b ls rt o:mapped gate ->lreach Yj5 gate q x ->w2n written<=w2n second ->YfkY Yj5 gate q xs written second ->YiQ x written second ->QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yah o ->YiQ z written second/\YxV z second=YxV x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id;rewrite Yfp6 in Id;subst b.
set(call:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:Yd1 call hp(YtC Ym7 written)[auth_row written a;auth_row second d]).
{ apply(YxZ x call hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(YfkW call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)as(top&Pt&Al&Size&New);split;[exists top,a,d;auto|].
exact(Yfqq x z hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs&_&L&_);rewrite(proj1 Mx)in L;exfalso.
exact(Yin(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L call z err(proj1 Mx)E).
Qed.
End QcSh.
Module QcSi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qnr Qex QG QY Qaf QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB QbJC Qdu Qab QFK QpX QbJg QaU.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q QbJM.
Import QbJf QbLX Qyp QbK QBp Qas.
Import QbM7.
Import QbM8 QbJL Qp6 QbIg Qo0 QbJC.
Example valid_insert_sites:allcalls(strlit "htab_set")Yi2= [Yfj2(strlit "written");Yfj2(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Theorem YiNf {F}(start parent gate chosen x t:state 64 F)ev written second key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Ycy parent Yj5 gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach Yj5 gate Yi2 chosen ->w2n written+88<=w2n second ->YiQ chosen written second ->YxV chosen written<=w2n key ->Ya chosen(strlit "authority")key ->lreach Yi2 chosen q x ->Yfpl(strlit "set_for")q=false ->YN q(strlit "htab_set")xs ->QJ.entry_call x(strlit "htab_set")xs b ls rt ->YiQ x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o -> (forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy parent YwC v ->Y7 v) ->Yfr0 gate written second ->YiQ t written second/\YxV t second=YxV x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(Yf0 _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=Yfj2(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:Yfpl(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yqu _ _ _ _ _ _ Body Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Pre))as Gate.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Full)))as C.
destruct(Yds x _ _ b ls rt _ _ _ 0%nat _ _ C Ent Yfgx eq_refl eq_refl)as(tab&_&Read&Tab).
change(Ya x(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(Yjk _ _ _ _ _(proj1(proj2 pair_local_scope))Full),W in Read;injection Read as<-.
destruct selection_shapes as(_&_&_&_&_&_&_&Stable).
assert(Kx:Ya x(strlit "authority")key)by(unfold Ya;rewrite(Yjk _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(Yfqy start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bound Path Mark Cs Arena(fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh(Yqu _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity)Call Enter)))as End.
destruct(YfkU start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)as(New&Keep).
- intros dst k T K;unfold Ya in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as<-;injection K as<-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold Ya in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcSi.
Module QcSj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qnr QG QY QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB QcY Qgk Qdu Qaj Qab QbJG Qvy QFK QpX QZ QbJh QbLL.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q QbJM.
Import QbM4 QbJf QbLX QbM6 Qyp QbK QBp Qas.
Example account_exists_end_quote:Ye9 Yl5(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcSi QbM8 QcSh.
Lemma YiNg f:Yfpn f=true ->YpT f=false ->arithmetic_reader 8 f=false ->List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold Yfpn in Write;apply orb_true_iff in Write as[Left|Right].
- unfold Yfpm in Left;apply existsb_exists in Left as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem YiNh {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Ycy parent Yj5 gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach Yj5 gate Yi2 chosen ->w2n written+88<=w2n second ->YiQ chosen written second ->YxV chosen written<=w2n key ->YxV chosen second<=w2n key ->Ya chosen(strlit "authority")key ->lreach Yi2 chosen site u ->Yfpl(strlit "set_for")site=true -> (forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy parent YwC v ->Y7 v) ->Yfr0 gate written second -> (forall q xs,YN q(strlit "get_code")xs ->YfkY Yj5 gate q xs written second) ->YiQ u written second/\YxV u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>YiQ x written second/\YxV x second<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(YZU x y written second ltac:(lia)Data Dom Byte Rows)|].
assert(Keep:YxV y second=YxV x second).
{ apply Yfj5;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(Yfqt Yi2 chosen P(Yfpl(strlit "set_for"))Yl5 Yfpn Mc(fun x y _=>Same x y)_ _(proj2 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdA no_reads YhD q Leaf x z o(Yda _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yqu _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:YiQ z written second/\YxV z second=YxV x second).
{ destruct(YpT f)eqn:Fee.
- exact(Yfqx parent gate ev written second second q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+destruct Ent as(vs&_&Look&_);pose proof(Yda _ _ _ _(proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
pose proof(Yb2 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)as Data.
split;[exact(YZU x z written second ltac:(lia)Data D B Rows)|].
apply Yfj5;unfold Yj;now rewrite(f_equal fst Data:memory z=memory x).
+destruct(YiNg f Ok Fee Read)as[Account|[->| ->]].
*exact(YiNd start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia) (or_intror eq_refl)Account Full Here Ent Rows E Good Cs Arena Inputs).
*exact(YiNe gate x z written second q xs b ls rt o(path_mapped _ _ _ _ M Gate)Full ltac:(lia) (Codes q xs Here)Rows Ent E Good).
*exact(YiNf start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End QcSj.
Module QcSk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qnr QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV Qlf Qau Qa7.
Import QbJB QcY Qgk Qdu Qab QbJG QFK QpX.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q.
Import QbM4 QbJf QbLX.
Import QUs Qam4.
Definition Y9b:=match YgN with While _ body=>body|_=>Skip end.
Example before_selection_quote:before_setter YfkC Yl5(arithmetic_reader 8)Y9b=true/\ YfkC Y2m=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiNi {F}(en before:state 64 F)written second:mapped en ->w2n written<=w2n second ->YiQ en written second ->lreach Y9b en Y2m before ->YiQ before written second.
Proof.
intros M Order Init Path.
refine(Yfqt Y9b en(fun v=>YiQ v written second)YfkC Yl5(arithmetic_reader 8)M(fun x y _=>YZU x y written second Order)_ _(proj1 before_selection_quote)Y2m before Init Path(proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YZU x z written second Order(YdA no_reads YhD q Leaf x z o(Yda _ _ _ _(proj1 M)P)E)D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair(vs&Args&Look&Tick)E Flow.
pose proof(Yda _ _ _ _(proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YZU x z written second Order(Yb2 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)D B Pair).
Qed.
Example iteration_setter_scope:inside_mark YfkA YfkB Y9b=true/\ List.filter YfkA(subs Y9b)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfkD].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiNj {F}(en u:state 64 F)q args key written second:mapped en ->w2n written<=w2n second ->YiQ en written second ->lreach Y9b en q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach Y9b en Y2m before/\YiQ before written second/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YD5,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yi2 chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(YfkG Y9b en u q args key(proj1 iteration_setter_scope)(proj2 iteration_setter_scope)Path Here K)as(before&chosen&Visit&Rest).
exists before,chosen;exact(conj Visit(conj(YiNi en before written second M Order Init Visit)Rest)).
Qed.
End QcSk.
Module QcSl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qnr Qex QG QY Qaf QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB QbJC Qdu Qab QFK QpX Qel QbJh QbJo.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q QbJM.
Import QbM5 QbLX Qyp QbK QBp Qas.
Import QbM7.
Import QbM8 Qp6 QbIg Qo0 QbJC.
Import QcSj QcSk QcSi.
Theorem YiNk {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Ycy parent Yj5 gate ->Yfkj parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->w2n written+88<=w2n second ->YN site(strlit "htab_set")xs ->lreach Yj5 gate Y9b iter ->YiQ iter written second ->lreach Y9b iter site u ->(forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy parent YwC v ->Y7 v) ->Yfr0 gate written second -> (forall q args,YN q(strlit "get_code")args ->YfkY Yj5 gate q args written second) ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->YxV u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(Yqu _ _ _ _ _ _ Iter Visit)as Path.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Iter)))as Mi.
destruct(YiNj iter u site xs key written second Mi ltac:(lia)Init Visit Here K)as(before&chosen&P&Seed&K0&Test&Kc&NZ&Suffix).
destruct(Yfqz _ gate before chosen key(Yqu _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond&Body).
assert(Bounds:forall local,local=written \/local=second ->YiQ chosen written second/\YxV chosen local<=w2n key).
{ intros local Which;exact(Yfqw start parent gate before chosen written second local key M Base Root Pre Warm W S Zero Cond ltac:(lia)Which Seed K0 Test Kc NZ Cs Arena(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh(Yqu _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity)Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair&Bw).
pose proof(Yf0 _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:Yfpl(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)(Yaa _ _ _ _ Path)))as From.
destruct(Yds u _ _ b ls rt _ _ _ 0%nat _ _(YJ _ _(proj1 M)_ _ From)Ent Yfgx eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(Yjk _ _ _ _ _(proj1(proj2 pair_local_scope))Path),W in Read;injection Read as<-.
exact(proj2(Yfqy start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bw Suffix Dest Cs Arena(fun q args x b ls rt Path Call Ent=>Queries q(strlit "account_exists")args x b ls rt(Yqu _ _ _ _ _ _ Body Path)ltac:(vm_compute;reflexivity)Call Ent))).
- assert(Dest:Yfpl(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)(Yaa _ _ _ _ Path)))as From.
destruct(Yds u _ _ b ls rt _ _ _ 0%nat _ _(YJ _ _(proj1 M)_ _ From)Ent Yfgx eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "set_for")tab)in Read.
unfold Ya in Read;rewrite(Yjk _ _ _ _ _(proj2(proj2 pair_local_scope))Path),S in Read;injection Read as<-.
exact(proj2(YiNh start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End QcSl.
Module QcSm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qnr QJ SiteTracker QeN Qch QE7 Q7X QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB QbJC QcY Qgk Qdu Qab Qbm QbJG QFK QpX QbJg.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 bodyof Yi guestAst.
Import Q6q.
Import QbLX.
Import QUs Qam4 QcB QcSk.
Definition YiNl(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition YiNm(p:prog 64):=YiNl p||Yl5 p.
Example iteration_traversal_checks:Ye9 YiNm(fun _=>false)Yj5=true/\ forallb(fun p=>negb(YiNm p) ||forallb(fun q=>negb(YfkT q))(subs p))(subs Yj5)=true/\ List.filter YiNl(subs Yj5)=[Y9b] /\ List.filter(Yjr YiNl)(subs Yj5)=[YgN] /\ inside_mark YiNl Yfic Yj5=true/\ Ye9 Yfis Yfit Y9b=true/\ forallb(fun p=>negb(Yfis p) ||forallb(fun q=>negb(Yfic q))(subs p))(subs Y9b)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiNn {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->Yjr mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[Yjr];try exact M;try(apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.
Lemma YiNo {F} root(start t:state 64 F)q mark parent:mark root=false ->List.filter(Yjr mark)(subs root)=[parent] ->lreach root start q t ->mark q=true ->exists s,lreach root start parent s/\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(Yjr mark)(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(YiNn _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.
Theorem YiNp {F}(gate iter:state 64 F)written second:mapped gate ->w2n written<=w2n second ->YiQ gate written second -> (forall x,lreach Yj5 gate Y9b x ->forall r t,YiQ x written second ->evaluate(Y9b,x)=(r,t) ->YaZ r ->YiQ t written second) ->lreach Yj5 gate Y9b iter ->YiQ iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check&Scope&Only&Parent&_).
assert(On:YiNl Y9b=true)by(vm_compute;reflexivity).
destruct(YiNo Yj5 gate iter _ YiNl _ ltac:(vm_compute;reflexivity)Parent Path On)as(h&Visit&Edge).
pose(P:=fun x:state 64 F=>YiQ x written second).
assert(Head:P h).
{ refine(Yfib Yj5 gate P(fun x y=>YZU x y written second Order)YiNm YfkT(fun _=>false)YgN h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+assert(In:List.In p(List.filter YiNl(subs Yj5)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YZU x t written second Order(YdA no_reads YhD p Pure x t r(Yda _ _ _ _(proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->YfkT p=true ->YfkT q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[YfkT];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(YZU h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End QcSm.
Module QcSn.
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
Import words.
Import QbKN QbLa QbLe QbEo QaN QqW QQv Qbb QbLQ QaT Qbs QbLT QbLU QbLZ QbLO QbMC QbMA Qat Qxe QOa Qbf Qae Qnr Qex QG QY Qaf QJ Qaq QeN QU Qch QE7 Q7X QQ QN QT Qac Qaw Qah QGV QbIn Qlf Qau Qa7 QbJB QbJE Qdu QfU Qab QbJG Qvy QFK QpX QPD QdC Qel QbJI QbJg QbJh QbJi QbJo QCb Q6q QbJM QbLX QbM6 QbLb Qyp QbK QBp Qas QbM8 QbIg Qam4 Qo0 QbJC QcSk QcSl QcSm QbLL QbM9 QbMB QbMD QcSf QcSg QaW SiteTracker QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Opaque arithmetic_reader arithmetic_read_only Ye9.
Definition YiNq {F}:=YiNW(@Yfr7 F)(@YfkY F)(@Yfq3 F).
Definition YiNr {F}:=YiNW(@YfrK F) (@YfrH F)(@YfrI F).
Lemma YiNs {F}(en gate:state 64 F)written second:YiNq en ->lreach Ycy en Yj5 gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yfr0 gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(Yf0 _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with YN _ ?f _=>pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here ltac:(discriminate))as Source;change(Yfr4 Yj5 gate site f xs written second)in Source;exact(Source u b ls rt Path Ent)end.
Qed.
Theorem YiNt {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->(forall key,List.In key YAP ->Yil start key) ->(forall v,reached Ycy en YwC v ->Y7 v) ->Yfkj en ->YiNq en ->forall gate written second,lreach Ycy en Yj5 gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfip f=true ->YpT f=false ->YN site f xs ->f<>strlit "htab_set" ->YhQ Yj5 gate(fun t=>YiQ t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(YfrA f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Prefix)ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx&Ts&Pub&Get&Commit).
destruct(YfUr en u site xs b ls rt(YJ _ _(proj1 Ms)_ _ Root) (reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Prefix)(Yaa _ _ _ _ Path))Here Ent)as(-> &ptr&n&Ptr&Len&_).
refine(YiNU start _ t written second tx ptr n r Ms Base Full(YfmQ start en gate written Ms Base Root Prefix W)ltac:(lia)Ts Ptr Len Pub _ Commit(YZU u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)Run Good).
intros x V;exact(Yfq4 start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as At.
pose proof(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get&Commit).
pose proof(entry_body _ _ _ _ _ _(Yda _ _ _ _(YJ _ _(proj1 Ms)_ _ At)Path)Ent)as Id.
change(b=Yh guestFn_increment_nonce)in Id;subst b.
refine(YfqF _ t written second r(path_mapped _ _ _ _ Ms Full)(eq_trans(YQC _ _ _ _ Full)Base)ltac:(lia) (YZU u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)_ Commit Run Good).
intros x V;exact(Yfq4 start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(Yfq2 _ gate written second 5(path_mapped _ _ _ _ Ms At) (eq_trans(YQC _ _ _ _ At)Base)ltac:(lia)f site xs u b ls rt r t(Yfr5 f Q)(Yaa _ _ _ _ Path)Here Ent _ Pair Run Good).
pose proof(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
exact(Yfq4 start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q(entry_body _ _ _ _ _ _(Yda _ _ _ _(YJ _ _(proj1 Ms)_ _ At)Path)Ent) (Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as At.
exact(Yfix _ gate site xs written second(path_mapped _ _ _ _ Ms At) (eq_trans(YQC _ _ _ _ At)Base)ltac:(lia) (YfmR start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(YfkZ Yj5 gate site xs written second(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix)))ltac:(lia)Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Rows site u xs _ ls rt(Yaa _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path))Here Enter)as(h&child&warm&Heap&Limit&Ev&Slot&Ready&AwayRows).
assert(Eq:h=hp)by(change(Yn u h)in Heap;unfold Yn in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:Yd1 e hp(YtC Ym7 written)[auth_row written a;auth_row second d]).
{ apply(YxZ u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YiNu input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->YiNr en ->YiNq en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached Yj5 gate b e ->YfrI b e written second ->Yfq3 b e written second).
{ intros b e Visit(Setters&Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(Yfpb input ctxt s0 k en gate written second _ v a d D Root Prefix W(reached_trans _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach Yj5 gate site u ->QJ.entry_call u f xs b ls rt ->reached Yj5 gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Journal:forall p x,reached Yj5 gate p x ->YfrJ x written).
{ intros p x At log J;exact(YfrC start en gate x written p log(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)) (Qaw.Yab _ _ _ D)Root Prefix W At J). }
cbv beta iota zeta delta[YiNr YiNq YiNW]in Raw|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(Yfpb input ctxt s0 k en gate written second _ _ a d D Root Prefix W(Into _ _ _ _ Path Ent) (Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;exact(Query _ _(Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get&Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
*pose proof(YfrA f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx&Ts&Pub&Get&Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)(reached_trans _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem YiNv input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->YfrP en ->YiNX en ->YiNr en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts&Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach Yj5 gate site u ->QJ.entry_call u f xs b ls rt ->reached Yj5 gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached Yj5 gate(bodyof name)e ->YfrI(bodyof name)e written second).
{ intros name e Ok At;apply(YfrO input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia)At Ok);split.
- intros g u I Path;exact(Accounts g u I(reached_trans _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d(reached_trans _ _ _ _ _ _ At Path)). }
assert(C:code gate=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Pre))).
cbv beta iota zeta delta[YiNX YiNr YiNW]in Mut|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _(Yda _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d(Into _ _ _ _ Path Ent)H).
apply(YxZ u _ hp hp _ _ Pair(N.le_refl _)eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _(Yda _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account(Into _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_&Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
*pose proof(YfrA f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx&Ts&Pub&_&Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
Qed.
Theorem YiNw {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) -> (forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy en YwC v ->Y7 v) ->Yfkj en ->YiNq en ->forall gate written second site s xs,lreach Ycy en Yj5 gate ->lreach Yj5 gate site s ->Yfic site=true ->YN site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YiQ gate written second ->YiQ s written second/\ forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->Ya s(strlit "authority")key ->YxV s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>YiQ x written second).
assert(Codes:forall q args,YN q(strlit "get_code")args ->YfkY Yj5 gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q(strlit "get_code")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call ltac:(discriminate)). }
pose proof(YiNs en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach Yj5 gate Y9b iter ->P iter -> (forall p,Yfis p=true ->ProofBatch0063.QfU.Yxm Y9b iter P p) /\ (forall p f args,Yfit f=true ->YN p f args ->YhQ Y9b iter P p f args)).
{ intros iter Iter Initial.
refine(Yfiu start iter Y9b written second M(reached_trans _ _ _ _ _ _ Gate(Yaa _ _ _ _ Iter))ltac:(lia)_).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(Yqu _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(YfkU start gate q args written second M Base Gate Order W S Call u b ls rt r t Full Pair Ent Run Good(fun tab key=>YiNk start en gate iter u ev written second q args b ls rt tab key M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(YpT f)eqn:Fee.
+exact(proj1(Yfqx en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix ltac:(lia)(or_introl eq_refl)Fee u b ls rt r t Full Pair Ent Run)).
+exact(YiNt start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_&_&Only&_&Inside&Check&Scope).
assert(Each:forall iter,lreach Yj5 gate Y9b iter ->P iter).
{ intros iter Visit;apply(YiNp gate iter written second Mg ltac:(lia)Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves&Calls).
exact(YET Y9b x P Yfis Yfit(path_mapped _ _ _ _ Mg(Yaa _ _ _ _ At)) (fun x y _=>YZU x y written second ltac:(lia))Leaves Calls Check r t Initial Run Flow). }
destruct(Y3D YiNl Yfic Yj5 gate s site Inside Path Mark)as(body&iter&Bind&Visit&LocalPath).
assert(In:List.In body(List.filter YiNl(subs Yj5)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves&Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(YiNk start en gate iter s ev written second site xs b ls rt tab key M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(Yfib Y9b iter P(fun x y=>YZU x y written second ltac:(lia))Yfis Yfic Yfit site s(path_mapped _ _ _ _ Mg(Yaa _ _ _ _ Visit))Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem YiNx {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) -> (forall k,List.In k YAP ->Yil start k) -> (forall v,reached Ycy en YwC v ->Y7 v) ->Yfkj en ->YiNq en ->Yfie en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(YiNw start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma YiNy {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaP _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YiNz {F}(en:state 64 F)lower:lower<=clock(snd(evaluate(Ycy,en))) ->YiNZ lower en ->YiNZ 0 en.
Proof.
intros End(R&Old&J0&Dt&Wm).
pose proof(YiNy _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B(Time _ _(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ A)B))C).
- unfold YiNY in*.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(Yaa _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
pose proof(reached_trans _ _ _ _ _ _ G(Yaa _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by(apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _(reached_trans _ _ _ _ _ _ Run X))).
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
pose proof(reached_trans _ _ _ _ _ _ G(Yaa _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by(eapply YfrA;eassumption).
rewrite Fun in Here.
pose proof(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
*intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T(Time _ _(reached_trans _ _ _ _ _ _ Run(reached_trans _ _ _ _ _ _ V X)))).
*intros x X _;exact(C x X(Time _ _(reached_trans _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _(YbI _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End QcSn.
Module QcSo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qnr QJ SiteTracker QeN QE7 Q7X QN QT.
Import extra.
Import Qlf Qau Qa7 QbJB Qdu Qab QFK QpX Qhl QbIg Qnr QcK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI QJ QN QT Qfp QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfx.
Import Qxe SiteTracker.
Import QaX QBb QbLO Qat.
Import QSM.
Local Opaque evaluate Yi guestAst.
Import QaW SiteTracker QcK.
Import panProps.
Import Lia.
  Lemma writer_clock {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaP _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcSo.
Module QcSp.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI Qaz.
Import SourceSemantics.
Import QhK Qdu Qao Qdj Qav Qbo.
Import asm.
Import panLang.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QOl.
Import QBT QaEk Qac4 QkV.
Import Qxe Q6C Qbg QcT QaW Qaz Qad0.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiO0 {F}(en t:state 64 F)rv:evaluate(Yd1m,en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq Yd6C Yd6D),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite Y4r;intro Run.
pose proof(Yd9h _ _ _ _ _ _ Run)as NZ.
destruct(YdE _ _ _ _ _(fun s z w E=>no_return_sound(Yd6C,s)eq_refl _ _ E w eq_refl)Run)as(mid&Call&Rest).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&rt&v&u&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.
Lemma YiO1:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiO2 {F}(en fin entry:state 64 F)rv:code en=Yi ->evaluate(Ya0,en)=(Some(panSem.Return rv),fin) ->reached Ya0 en Ycy entry ->clock fin+1<=clock(snd(evaluate(Ycy,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init End At)as(site&x&Call&R&Sub).
rewrite depth_message_origin in R,Run;rewrite Y4r in Run.
destruct(Ya4 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(YaS _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[discriminate Call|].
unfold YboX in E,Run;inversion E;subst.
destruct(Yd69 false _ _ _ _ _ _ _ Run)as(val1&z1&Read1&Body1& ->).
match goal with H:eval en _=Some _|- _=>rewrite H in Read1;injection Read1 as<- end.
rewrite depth_environment_shape in Path,Body1.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[discriminate Call|];inversion Step;subst.
destruct(Yd69 false _ _ _ _ _ _ _ Body1)as(val2&z2&Read2&Body2& ->).
match goal with H:eval(set_var _ _ _)_=Some _|- _=>rewrite H in Read2;injection Read2 as<- end.
destruct(Ya4 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[discriminate Call|];inversion Step';subst.
+destruct(YdE _ _ _ _ _(fun s z w E=>no_return_sound(depth_authorizations,s)YiO1 _ _ E w eq_refl)Body2)as(after&Auth&Suffix).
pose proof(YiO0 _ _ _ Suffix)as Tick.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+assert(Code:code v=Yi)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(YaS _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End QcSp.
Module QFi.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QdM QJ Qaq Qbm Qaj QN SiteTracker QfC QaU.
Open Scope N_scope.
Import QQ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq.
Open Scope N_scope.
Import QN QT QaW Qbm QaU QcK.
Import QpX SiteTracker Qdu Qab Qaj.
Local Opaque evaluate Yi guestAst.
  Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaZ o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YN a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:Ye9 phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaZ o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Ms.
refine(YET p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaP _ _ _ _(Yaa _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqu _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqu _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia) (Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Yaa _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition YiO3 q u:=exists a v,phrase a=true/\lreach root en a v/\cut<=clock v/\P v/\reached a v q u.
Definition YiO4 q u:=exists a v f xs b ls rt,callee f=true/\lreach root en a v/\YN a f xs/\ QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock call/\P call/\reached b call q u.
Theorem YiO5 q u:Ye9 phrase callee root=true ->P en ->reached root en q u ->cut<=clock u -> (lreach root en q u/\Ye9 phrase callee q=true/\P u) \/YiO3 q u \/YiO4 q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex&Ok&Ps)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(YdMW _ _ _ _ Edge)as[Step|(f&xs&ls&rt&Here&Enter& ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ye9]in Ok;rewrite Hit in Ok.
+lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[Ye9]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[Ye9];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(YbI _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YI _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QFi.
Module QcSq.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QJ QN SiteTracker QfC.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QG QJ.
Open Scope N_scope.
Import QN QT QcK.
Import QpX SiteTracker Qdu Qab.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
Import Q80.
Local Opaque evaluate Yi guestAst.
  Lemma YiO6 {F} p q(s:state 64 F)r u:reached(Seq p q)s r u ->r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma YiO7 {F} g p q(s:state 64 F)r u:reached(If g p q)s r u ->r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0/\reached p s r u) \/(w=n2w 0/\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma YiO8 {F} x sh e p(s:state 64 F)r u:reached(Dec x sh e p)s r u ->r=Dec x sh e p \/exists val,eval s e=Some val/\sh=shape_of val/\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma YiO9 {F} key sh f args tail(s:state 64 F)r u:reached(DecCall key sh f args tail)s r u ->r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt/\ (reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\shape_of val=rt/\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma YiOA {F} dst f args(s:state 64 F)r u:reached(Call(Some(dst,None))f args)s r u ->r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma YiOB {F} k x e(s:state 64 F)r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiOC {F} (s:state 64 F)r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiOD {F} e(s:state 64 F)r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
End QcSq.
Module QcSr.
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
Import SourceSemantics Parameters.
Import Qbc QZ QbJ2 Qxe Qo0 SiteEm SiteTracker QJ QQ QT QN Qnr QcSq Q2g QbMo Qp6 QcK Qav QbIr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition YiOE(q:prog 64):bool:=Yftk q|| (bool_decide(List.length(ep_subs q)=List.length(ep_subs(YMt true))) &&bool_decide(ep_callees q=ep_callees(YMt true))).
Definition YiOF:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YiOG:=match YiOF with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match YiOG with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match YiOG with Seq _ p=>p|_=>panLang.Skip end.
Definition YiOH:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Yoy f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YiOH.
Lemma YiOI:forallb(YaG YiOE in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))YiOF.
Proof. reflexivity. Qed.
Example lookup_shape:YiOF=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YiOG.
Proof. reflexivity. Qed.
Example after_shape:YiOG=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(YiOE q))[destroy;YiOF;YiOG;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.
change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem YiOJ {F}(s:state 64 F)q u:mapped s ->Y29 s ->reached destroy s q u ->YiOE q=true ->False.
Proof.
intros M(ts&tab&Ts& (Dom&Stored) &Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&P6&_).
rewrite destroy_shape in At;destruct(YiO8 _ _ _ _ _ _ _ At)as[Eq|(v&LoadedValue&_&In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
rewrite lookup_shape in In;destruct(YiO9 _ _ _ _ _ _ _ _ In)as[Eq|(pc&ls&rt&Enter&In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=Yi)by exact(proj1 M).
destruct In1 as[In1|(old&z&Get&_&_&In1)].
{ pose proof(YaS YiOE in_lookup YiOI pc(set_locals ls(dec_clock entry))q u C(YeL YiOE in_lookup YiOI entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Yds entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0& -> &V0&K0).
destruct(Yds entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1&_&_&K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaT).
rewrite T in V0;injection V0 as<-.
pose proof(Ycxm(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in*.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite after_shape in In1;destruct(YiO6 _ _ _ _ _ In1)as[Eq|[In2|(m&Run&_)]].
- rewrite<-after_shape in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(YiO7 _ _ _ _ _ _ In2)as[Eq|(w&_& [(_&In3)|(_&In3)])].
+rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+rewrite(YiOD _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+rewrite(YiOC _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:YiOE(YMt true)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YiOK {F}(s u:state 64 F):mapped s ->Y29 s ->reached destroy s(YMt true)u ->False.
Proof. intros M E At;exact(YiOJ s _ u M E At delete_is_a_write). Qed.
Theorem YiOL {F}(s u:state 64 F)site:mapped s ->Y29 s ->reached destroy s site u ->Yftk site=true ->False.
Proof. intros M E At K;refine(YiOJ s site u M E At _);unfold YiOE;rewrite K;reflexivity. Qed.
End QcSr.
Module QcSs.
Import QcSg QcSn Q2g QcSr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJo QbMF QbJC QbMo Qam QbMG QbJ5 QbJ9 QbJ8 QbJ4 Qxe QbIr QJ Qaf QG QaQ QaE QQ QT QN QY Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbMr QbMs.
Definition YiOM {F}(en:state 64 F):= (forall u,reached Ycy en(YMt false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y29 writer) /\ Yfkj en/\YiNr en/\ (Yftp en(fun _=>True) \/Yftn en/\Yftp en(fun x=>x<>Ybb(strlit "ts")40)).
Import SourceSemantics Parameters.
Import Qlh Qaw Qah Qyp QBp Qas.
Theorem YiON input ctxt s0 k en ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 -> (forall v,reached Ycy en YwC v ->Y7 v) ->Yfrz en ->YiOM en ->YfiI en.
Proof.
intros D start Root Active Low Room Arena Seed(Journal&Destroy&Warm&Nonfee&Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(Yfs1 input ctxt s0 k en D Root Seed)as Keys.
pose proof(YiNx start en ev Active Low Room M(Yab _ _ _ D)Root(YG6 _ _ D)(Qyp.YZA _ _ _ _ D)Arena Warm(YiNu input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+destruct(Yfs4 en u(proj1 Me)At)as(writer&Prior&Path).
exfalso;exact(YiOK writer u(path_mapped _ _ _ _ Me Prior)(Destroy writer Prior)Path).
+destruct(Journal u At)as(bs&tx&msg&fence&first&owns&log&Rows&Own&G).
exact(YfiW en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[Ybb(strlit "ev")168;k;v]))as[(k1&v& ->)|Cold].
{ exact(Yfkl start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[Ybb(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key&value& ->);destruct Insert as[Legacy|(Rows&_)].
- apply(YfiZ en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+discriminate.
+discriminate.
+exact Logic.I.
- exact(Yfto input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(YfiZ en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic(x=Ybb(strlit "ts")24))as[->|Other].
+assert(Mark:Yftk site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(Yfs2 Yftk en s site(proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me)Visit Mark)as(w&Hit&Path).
exfalso;exact(YiOL w s site(path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (SiteTracker.Yaa _ _ _ _ Path)Mark).
+destruct(Yfic site)eqn:Pair.
2:{ assert(ColdRow:x<>Ybb(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_&Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(Yfig site x key value H Pair)as LocalArg.
destruct LocalArg as(name& -> &N);exact(Yfif input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJo QbMF QbJC QbMo Qam QbMG QbJ5 QbJ9 QbJ8 QbJ4 Qxe QbIr QJ Qaf QG QaQ QaE QQ QT QN QY Qac QbMr.
Import QbLO QbMs SiteTracker.
Import QbMt.
Theorem YiOO {F}(en:state 64 F):code en=Yi -> (forall u,reached Ycy en(YMt false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) -> (forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y29 writer) ->Yfkj en ->YiNr en ->Yftn en ->Yftr en ->YiOM en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(Yfts en C Account))))))).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QSM QbMt QbMr Qxe QbLO Qat QaQ QG Qaf QJ SiteTracker QT QN.
Import QbMs QbMo QbJo QbIr QaE QbJ4 Qah QQ QY.
Import finite_map.
Import QcSd.
Theorem YiOP input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->YiNJ en ->YiNX en -> (forall u,reached Ycy en(YMt false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) -> (forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y29 writer) ->Yfkj en ->YiOM en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YiNK en C Cats)as(Reads&Accounts&Codes).
exact(YiOO en C Journal Destroy Warm(YiNv input ctxt s0 k en D Root Reads Mut)Codes Accounts).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QuA Qag Qcl QaG Qao QbMs QbJ5 QbJ2 QbQR Qxe QbIr QY QJ Qaf QG QcK QbEr QQ QN QT QbEs Qac Qaw Qah Qdj QZ QE7 QaEx Qas QBp Q5S Qco Q1p QbOe QcP Qcc QZE QRt QRI Q6C QaI.
Definition YiOQ {F}(en:state 64 F):=forall ev msg te count,YE en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya0 en Ycy entry ->Yfz9 en msg/\YiOM entry.
Theorem YiOR input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiOQ en ->reached QG.entry_call start Ya0 en ->reached Ya0 en Ycy entry ->Y7 en ->YE en ev ->scratchStart<=w2n ev ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->Yek(w2n addr)(globals en) -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Yfs Ycy entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(Yf9Z en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YfzA en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfiJ input ctxt s0 k entry D At(YiON input ctxt s0 k entry ev D At Active Low(proj1 Cells) (fun v V=>YbqO start en v YwC M(Yab _ _ _ D)Depth Arena(reached_trans _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
apply(YfVB input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(YbpF f Class)as[->|[->|Other]].
- exact(YbpB start u q xs b ls rt addr M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit)Here Enter High).
- exact(YbpD input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(Yg2s input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg2t entry(YJ _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End QcSs.
Module QcSt.
Import QcSg QcSn QcSs.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qaj Qao QbJ2 Qxe QY QJ Qaf QG QZE QcK QbEr QQ QT QbEs Qaw Qah Qdj QE7.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5S Q1p QZE QaI Qai QbQa Qrt QcSp.
Open Scope N_scope.
Definition YiOS {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya0 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya0,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->YiOQ en.
Theorem YiOT input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg3D start(lower+1) ->Yg3E start(lower+1) ->YiNa start(lower+1) ->YiOS start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same(rv&fin&Result&Cut)ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YiO2 en fin entry rv(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Step))Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(YiNc entry(YiNz entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound) (Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiOP input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg36 input ctxt s0 k prep en lower ev msg te count D U P(Yg3G start(lower+1)M(Yab _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcSt.
Module QcSu.
Import QcSg QcSn QcSs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qaj Qao QbJ2 Qxe QY QJ QG QZE QcK QbEr QQ QT QbEs Qaw Qah Qdj QE7.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5S Q1p QZE QaI Qai QbQa Qrt QaW.
Open Scope N_scope.
Definition Y1a {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya0 en ->Yx en=Yx prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->YiOQ en.
Theorem YiOU input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg3D start(lower+1) ->Yg3E start(lower+1) ->YiNa start(lower+1) ->Y1a start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YaP _ _ _ _ ToEntry)as Bound.
destruct(YiNc entry(YiNz entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound) (Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiOP input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg36 input ctxt s0 k prep en lower ev msg te count D U P(Yg3G start(lower+1)M(Yab _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcSu.
Module Qi6.
Import QcSg QaJ.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qao QbJ2 Qxe QJ QG QZE QcK QbEr QT QbEs QE7.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5S Q1p QZE QaI Qai Qrt.
Open Scope N_scope.
Import QcSt QcSu.
  Definition YhY {F}(start:state 64 F)lower:=Y1a start lower/\YiOS start lower.
Lemma YmU {F}(start:state 64 F)low high:low<=high ->YhY start low ->YhY start high.
Proof.
intros Le(Exit&Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia)Step Same ltac:(lia)).
- intros prep en At Time Step Same(rv&fin&Done&Last).
exact(Ret prep en At ltac:(lia)Step Same(ex_intro _ rv(ex_intro _ fin(conj Done(N.le_trans _ _ _ Le Last))))).
Qed.
Theorem YiOV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg3D start(lower+1) ->Yg3E start(lower+1) ->YiNa start(lower+1) ->YhY start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(YiOU input ctxt s0 k lower D U P Cat Create Sites) (YiOT input ctxt s0 k lower D U P Cat Create Sites)).
Qed.
  Theorem YiOW input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg3D start(lower+1) ->Yg3E start(lower+1) -> (lower<=clock start ->YiNa start(lower+1)) ->YhY start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower(clock start))as[InRange|Past].
- exact(YiOV input ctxt s0 k lower D U P Cat Create(Sites InRange)).
- split;intros prep en At Time;pose proof(Yay _ _ _ _ At);lia.
Qed.
End Qi6.
Module Qfg.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qhk Qaq QaN6 Q1n Qdo Qc9 QaU QaW QcK Qai.
Local Open Scope N_scope.
Local Opaque evaluate.
  Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=forall en r fin,reached QG.entry_call start YaL en ->evaluate(YaL,en)=(r,fin) ->Yah r ->c<=clock fin+1 ->forall site s xs b ls rt,reached YaL en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->forall field h tab key,YEK(set_locals ls(dec_clock s))field h tab key ->YcPV(set_locals ls(dec_clock s))tab \/Yd5Q(set_locals ls(dec_clock s))tab.
  Definition YiOX {F}(start:state 64 F):Prop:=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).
Lemma setter_tables_up {F}(start:state 64 F)c d:c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia)site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.
Lemma Yiv {F}(start:state 64 F)c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c(c+1)ltac:(lia)). Qed.
Lemma setter_tables_untimed {F}(start:state 64 F)c:Yf9c start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
  Coercion setter_tables_untimed:Yf9c>->setter_tables_from.
Lemma YiOY {F} root(en fin s z:state 64 F)r q p:evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.
Lemma YiOZ {F} root(en s z:state 64 F)q p:reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(YaP _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.
Lemma YiOa {F} root(en fin s:state 64 F)r p:evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(YaP _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.
  Lemma call_above_exit {F} root(en fin s:state 64 F)r site f xs b ls rt:evaluate(root,en)=(r,fin) ->reached root en site s ->YN site f xs ->QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(YiOY _ _ _ _ _ _ _ _ Run(YbI _ _ _ _ _ _ _ _ _ Hit Here Enter)E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs&_&_&Tick);lia.
Qed.
Lemma timed_setter_frames {F}(start en fin:state 64 F)r c addr:setter_tables_from start c ->reached QG.entry_call start YaL en ->evaluate(YaL,en)=(r,fin) ->Yah r ->c<=clock fin+1 ->Yd5S en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia)field h tab key Fields).
Qed.
End Qfg.
Module QcSv.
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
Import QyQ QcK Q1p.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI QG.
Import SourceSemantics.
Import Qjh QhK Qdu Qao Qdj Qcc.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QZE QaEp QWs Qas Q1p.
Definition YiOb {F}(start en:state 64 F):=forall ev rec msg,reached QG.entry_call start Ya0 en ->YqA en ev rec ->w2n rec+104<=w2n ev ->Yd4 ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->Y7 en ->Ybpb en ev rec.
End QcSv.
Module QfL.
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
Import Qmq QcC Qjn Qfk QYy QeY QFh Qat QDz Qvk Qnn QaE Qcv QeG QYA Qo5 Qgz QwJ QeK QaQ Qar Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yjh {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=let builder:=BuilderKeyBuffer buf in YZ s bs tx msg fence first X/\ exists item address inner,Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg item/\ (forall c k,YV item c k ->YU log YP c k) /\ (forall b len,X b len ->forall c k,YV item c k ->YU b len c k) /\ YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\ (forall q,List.In q inner ->Yau(fun b len=>X b len \/Yop ws item b len)q).
Theorem YEb(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa s frames).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart) (owns&Own&Full)Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(exists p r,List.In(p,r)frames/\YcK s p b len) \/Yop ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Ylq s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YJa s hp q d size Rq Seg));lia. }
assert(Base:YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(Yet s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len(p&r&I&Rel)c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.
Theorem YiOc(t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall p r,List.In(p,r)frames ->forall b len,YcK t p b len ->X b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros(RT&item&address&next& (Placed&Prefix) &Gaps&Loc&High& (nextP& (rn&Data) &Floor) &Saved)Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(YFS t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len(Back p r I b len Rel)c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YDQ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first next q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya8 t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_&p&v&Hit&Rel)|(Above&w&it&Now&Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End QfL.
Module Qqt.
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
Import QhU Qmq QcC Qgf Qat QZ Qag QZy Qa5 QbR QaV Qa8 QlY Qbg Qaf QJ Qb0 QlL Qgw QwJ QfL QaxO QN Qar QG Qay QayG.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_setup:Yft Yd7 YeW1 YeW0 Yb7=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YiOd input ctxt s0 k sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yb7 sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->Ya5 start ws/\exists kb,FLOOKUP(globals sys)Yeo=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfXz input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
exists key;split;[|rewrite Other in Ws;injection Ws as<-;exact Room].
rewrite(proj2(Yaj _ _(proj1(proj2(proj2 evm_startup_checks)))YeB st _ sys Cs eq_refl From));exact Named. }
destruct(Y7F input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
Local Opaque guestAst Yi.
Theorem YiOe input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yb7 x ->YaI x child rec frames ->w2n bs<=w2n log ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->exists ws kb,Ya5 start ws/\ FLOOKUP(globals x)Yeo=Some(ValWord kb) /\ Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa x((child,rec)::frames)).
Proof.
intros D start builder Site C Before(Full&Floor&Own&Order&Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws&item&Loc&Placed&Cache&Group).
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(YiOd input ctxt s0 k x ws D Site Name)as(Work&kb&Key&PW).
pose proof(YlJ bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child0&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,Yop ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YQK x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(YEb x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _(proj2(proj1(Yho start x bs tx msg fence first Full Floor Own))child rec frames C)Before _).
- destruct Own as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(YP5 x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YU;lia.
+intros b len R;specialize(Band b len R);unfold YU;lia.
Qed.
End Qqt.
Module Qpk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb QiK Qg8 BBCopy QqZ QoX Qoy QcM Qaw QbZ Qah QqA QQ Qai Qq1 Qd7 Qrz QN Qht QG QsN Qsj QnO QfO QgO QrG Qsw Qsm Qq3 QsQ QsS QsV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma YiOf input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->YiBT start lower ->YiBR start lower ->Yg9l start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(YPz a(w2n op)))as[Light|Heavy].
{ apply(Yg52 _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(YiGH input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold YPz.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(YiAd(dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold YiAa in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x))).
{ intros([E|I] &C);[apply Heavy;unfold YPz;assert(Ca:Yem a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;left;exact I.
+intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;right;exact I.
+intro C;apply Heavy;assert(Ca:Yem a)by exact C;unfold YPz;tauto.
- exfalso;apply Heavy;unfold YPz;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(classic(YbX start y))as[Done|Missing];[exact Done|].
refine(YiA2 _ x a y lower M(Qaw.Yab _ _ _ D)U P Cut Site eq_refl _ _ Bx _).
+rewrite Body,Ey;exact(N.le_refl _).
+pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yey x a ev rec eq_refl Current)Nest Buf)as[Keep|(Pub&_)].
*exfalso;apply Missing;apply(Yg52 _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0&R0&_) &_);pose proof Ex as((V&R&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
*rewrite Ey;exact Pub.
Qed.
Lemma YiOg input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->YB1 start lower ->YAV start lower ->YiBR start lower ->Yg98 start lower/\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(YiGI input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(YiOf input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(Yi9p input ctxt s0 k lower D M U P Warm(Yi9y _ _ Cr))as Fields.
pose proof(Yi9S _ _ M(Yi9V input ctxt s0 k lower D M U P(Yi9c _ _ M Fields)))as W4.
pose proof(YiB0 _ _(YiB2 _ _ _ Core))as B1.
pose proof(YiEu _ _ Paid)as G2.
split.
{ exact(Yi6M input ctxt s0 k lower D U P(Yi6S _ _(Yi7o _ _ B1))Warm(Yi7s input ctxt s0 k lower D U P B1 Warm G2(selected_call input ctxt s0 k lower D U P B1 Warm G2(Yi8y input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold YoZ in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(Yi6L input ctxt s0 k lower D U P(Yi6S _ _(Yi7o _ _ B1))Warm head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi7r input ctxt s0 k lower D U P B1 Warm G2 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi7t input ctxt s0 k lower D U P B1 Warm G2 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi8x input ctxt s0 k lower D U P Warm W4 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End Qpk.
Module Qh2.
Import QaJ QT QmC Qh0 Qmj Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa5 Qas Qcs QkI Qab QgA QfJ QmF Qa3 Qbr Qb8 Qap QaA QaR Qet Qkn.
Import Qah Qaw QQ Qai QcM BBCopy.
Import Qh0 QmC Qmj QeD Qe4.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiOh(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Yq6 head(clock y) ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->forall j,source_work YF YR(dec_clock x)=Some j ->YgDo(dec_clock x)y j ->YCa y base/\YFK x y credit.
Definition YiOi(start:state 64 HostMemory.HostMemory)lower:=forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->YgB0 x.
  Lemma YiOj(head:state 64 HostMemory.HostMemory)low high:low<=high ->Yq6 head low ->Yq6 head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.
Theorem YiOk input ctxt s0 k lower cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YiOh start lower ->YiOi start lower ->forall head,reached QG.entry_call start driver head ->Yli(Qb8.Yc8 head) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->YbX start x) ->Yq6 head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(Yay _ _ _ _(Yck head y(Qbr.prefix_next head x y Past On Run)));lia.
- pose proof(YgAp head(c+1)Seed(IH(c+1)ltac:(lia)ltac:(lia)))as Prev.
refine(YgAs start head lower c M(Yab _ _ _ D)Root U P ltac:(lia) (fun x Past On Time=>Banks x Past On ltac:(lia))_).
refine(YgDr input ctxt s0 k head c D M Root(fun x Past On Time=>Blocks head x Root Past On ltac:(lia))_).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia) (YiOj head(c+1) (clock y)ltac:(lia)Prev)Bank Arena base credit Meter Cap j Work Pending). }
exact(YgAp head cut Seed(Go(clock head)cut ltac:(lia) (N.le_refl _))).
Qed.
  End Qh2.
Module Qs5.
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
Import Qat Qag Qa5 QaV QlY Qbg Qaf QJ Qgw QN QG QcG Qh0 QaI Qbr QaR Qdh Qad.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_block_setup:Yft Yd7 YeW1 YeW0 Yb7=false.
Proof. vm_compute;reflexivity. Qed.
  Theorem YiOl input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yb7 s ->YgB0 s.
Proof.
intros D start Root.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _ C _ _ Visit)as Cs.
destruct(YcTH input ctxt s0 k st D Visit)as(hp&_&Hi&bs&tab&B&_&_&Gap&End&_).
exists bs;split.
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B.
- change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End Qs5.
Module Qs6.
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
Import QJ QT QN Qao QaI Qab Qa5 FrameIterationWork.
Import QaR Qbr Qkh QhK Qaa QQ QbL.
Import QdY QbO ProtectedGlobal QaX.
Import lemmas.
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ QbL Qaa Qaj Qab Qao.
Import Qee ProtectedGlobal QQ.
Import Parameters.
Import Qa5B Qf0 Qaj Qee QbO Qdu Qet QdY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiOm {F}(s:state 64 F)ev:=Yj s ev 32=panSem.Word(n2w 0).
Lemma YiOn {F}(s t:state 64 F)ev:Yx t=Yx s ->YiOm s ev ->YiOm t ev.
Proof. intros E L;unfold YiOm,Yj in*;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma YiOo {F}(s t:state 64 F)ev:(forall i,Ynv i ->Yj t ev i=Yj s ev i) ->YiOm s ev ->YiOm t ev.
Proof. intros K L;unfold YiOm;rewrite K by(unfold Ynv;auto);exact L. Qed.
Lemma YiOp {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YiOm s child ->YiOm t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yd8N s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold YiOm,Yj in*;rewrite Fields by auto;exact P.
Qed.
  End Qs6.
Module QcSw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ Qazq QEj Qhk Q1z QVP Qa9N Quq Qaa Qcl Qn5 QaM QaH QbD Qam Qbn Qao ProtectedGlobal Qag QZ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi YaL.
Lemma YiOq {F}(en:state 64 F)ev rec a:YjS ev rec[] ->scratchStart<=w2n rec ->List.In a(YbOF ev rec) ->scratchStart<=w2n a/\forall i,List.In i[48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros((Floor&Roof&Align) &Gap&Tail)Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i[<-|[<-|[<-|[]]]]E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiOr {F}(en:state 64 F)ev rec msg cap:mapped en ->YjS ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall q,YeZa q=true ->Yea YaL en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn[YeZa]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(YLH _ _ _ _ _ Run Flow)as ->.
destruct(YcLs _ _ s t Run)as(dst&v&m&Dest&V&_).
pose proof(proj2(Ybl s t _ _ Run))as Gl.
apply(YbOG s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(YiOq en ev rec a Geo Low InA)as(Floor&Apart).
unfold YbRM in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(YL0 YX0 Yo7 dispatch_writer_exclusion YaL FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as(w& ->).
apply(proj2(proj2(YbS s t _ _ dst w Dest V Run))).
exact(proj1(YbRD en s ev msg a _ _ dst(ValWord w)C Ev(Ycm en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link Ext Floor At Msg Dest V)).
- destruct(YL0 Y5b Yo7 dispatch_frame_nested YaL FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Frm v V)as(w& ->).
apply(proj2(proj2(YbS s t _ _ dst w Dest V Run))).
destruct(YbRI _ _ Frm)as(i&Inside&Da);rewrite Da in Dest.
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s(YfK(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(YdJ s _ ev i(eq_trans Same Ev))in Dest;injection Dest as<-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QcSw.
Module QcSx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag QYK Qdj Qpj QhF Qaf QaEu Qaq QJ QN QG.
Open Scope N_scope.
Local Definition YiOs:=strlit "cur_cont".
Local Definition YiOt:=enabled(YGl YiOs).
Local Example depth_record_frame_checked:forallb(entry_ok YiOs YiOt)(functions guestAst)=true/\ keeps_key YiOs YiOt Ya0=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiOu {F}(start entry caller:state 64 F)site args:code start=Yi ->reached QG.entry_call start Ya0 entry ->reached Ya0 entry site caller ->YN site(strlit "compute_jumpdests")args ->Ybpg(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(YJ _ _ Code _ _ At)as EntryCode.
destruct(YF6 start entry Code At)as(_&rec&Current&Cap).
destruct depth_record_frame_checked as(Table&Body).
pose proof(proj2(Yaj YiOs YiOt Table Ya0 entry _ _ EntryCode Body LocalVisit))as Same.
assert(Observe:YbqD site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold YiOs in Same.
exists rec;split;[now rewrite Same|].
exact(YbqI entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End QcSx.
Module QcSy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import QcSx Qa5s QaEo QaAL QlN Qaa Qao Qa9N Quq QQ Qbn QJ QN Qab Qac QG Qdj Qhk QY Qaq QbD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiOv {F}(start depth en:state 64 F)ev rec cap:mapped start ->reached QG.entry_call start Ya0 depth ->reached Ya0 depth YaL en ->YjS ev rec[] ->forall site args,YN site(strlit "compute_jumpdests")args ->YcQ YaL en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Depth Visit))as Ms.
destruct(YiOu start depth s site args(proj1 M)Depth Visit Here)as(actual&Cur&fp&sp&Fp&Sp&Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as<-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
exfalso;exact(YnQ 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t ex(proj1 Ms)Run). }
destruct(YbUx s t args b ls rt v Ms Enter Run)as(len& -> &Len&Fit).
destruct(Y2Y(set_locals ls(dec_clock s))t len fp sp v(proj1 Ms)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&End&Globals&Keep).
apply(YbOG s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcSy.
Module QcSz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcj Qai Qas Qdj QG QJ QQ.
Open Scope N_scope.
Definition YiOw(p:prog 64):=match p with|Seq panLang.Skip(Dec m One _(Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te") |_=>false end.
Theorem YiOx {F}(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ya0 en ->lower<=clock en ->Y7 en.
Proof.
intros M B U P At Cut.
refine(Yld YiOw start en Ya0 lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros[];reflexivity.
- intros[]tail;reflexivity.
Qed.
End QcSz.
Module QcT0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QEj Qhk Qqz Qcl QJ Qab QT QN.
Open Scope N_scope.
Definition YiOy f:=Ynd f&& (YbQ2 f||YbRL f||YbRJ f).
Local Opaque evaluate Yi YaL.
End QcT0.
Module QcT1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcSw Qazq QEj Qhk Qqz Qa9n Qa9p Quq Qa9N Qa9q Qac Qbn Qcl QJ Qab QY QT QN QbD QQ QG QZ Qaq Qaf Qav.
Open Scope N_scope.
Import QcT0 Qvy QNA Qxi Qgk QDq Qdu Qaq Qaf.
Definition YiOz(p:prog 64):=Yl5 p||YeZa p.
Definition YiP0(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>YbeY p f|_=>true end.
Example funding_dispatch_plan:Ye9 YiOz YiOy YaL=true/\ List.forallb YiP0(invariant_sites YiOz YaL)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi YaL.
Definition YiP1 {F}(en:state 64 F)ev rec cap:=forall site f args,List.In site(invariant_sites YiOz YaL) ->YN site f args ->Ybea f=true ->f<>strlit "compute_jumpdests" ->Ynd f=true ->YcQ YaL en(fun s=>root_credit s ev rec cap)site f args.
Theorem YiP2 {F}(start en:state 64 F)ev rec msg cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaL en ->YjS ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YiP1 en ev rec cap -> (forall site args,List.In site(invariant_sites YiOz YaL) ->YN site(strlit "compute_jumpdests")args ->YcQ YaL en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->Yea YaL en(fun s=>root_credit s ev rec cap)YaL.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(YbPs YaL en _(fun x y=>YzM x y ev rec cap)YiOz YiOy YaL(proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+exact(YbQ0 YaL en site ev rec cap(proj1 Me)Pure).
+exact(YiOr en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active&Cases).
destruct(YbQ2 f)eqn:Fee.
+unfold YbQ2 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
*exact(YbPm YaL en site args ev rec cap Me Geo).
*exact(YbPp YaL en site args ev rec cap Me Geo).
+destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(Ybea f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(YbOH YaL en site f args ev rec cap(proj1 Me)Active).
intros s b ls rt At Enter a InA;destruct(YbRL f)eqn:Read.
*pose proof(YJ _ _(proj1 Me)_ _ At)as C.
pose proof(YeL Y2O YbRL dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];pose proof(YaS Y2O YbRL dispatch_readers_closed _(set_locals ls(dec_clock s))_ st C No R)as Bad;discriminate Bad.
*destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:YiP0 site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan)site I)).
assert(Copy:YbeS site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply YbeZ in Copy;subst site;destruct Here as(_&Eq);change(YbeQ=args)in Eq;subst args.
exact(YbeW start s b ls rt a M Base(reached_trans _ _ _ _ _ _ Root At)Enter(proj1(YiOq en ev rec a Geo Low InA))).
-- destruct(YbRR f Cases)as[Fee'|Data].
++change(YbQ2 f=true)in Fee';congruence.
++pose proof(Ybeb f Data Different);congruence.
Qed.
End QcT1.
Module QcT2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QcT1 Q1n Qkk QaEu QYK QaEx QNA QTl Qdj Qhk Qbn Qa9N Qaa Qab QQ QG QN QJ QY Qaf Qah Qaw Qcl Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YaL.
Lemma YiP3 f:Ybea f=true ->f<>strlit "compute_jumpdests" ->List.In f Ybec.
Proof.
unfold Ybea;rewrite existsb_exists;intros(g&In&E)Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem YiP4 input ctxt s0 k depth en ev rec cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 depth ->reached QG.entry_call start Ya0 depth ->reached Ya0 depth YaL en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->YjS ev rec[] ->scratchStart<=w2n rec -> (forall a,List.In a(YbOF ev rec) ->Yd5S en a) ->YiP1 en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(YJ _ _(proj1 M)_ _ Depth)as C.
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as Root.
destruct(YF6 start depth(proj1 M)Depth)as(_&actual&Current&Init).
rewrite Ptr in Current;injection Current as<-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key Ynd)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(Yap _ _ Keys(b,set_locals ls(dec_clock s))Cs(YBk _ _ Keys _ _ _ _ _ _ Cs Enter Active)r t Run). }
apply(YbOG s t ev rec cap Live(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof;destruct InA as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:YgA en a).
{ intros p u Seen Mark;pose proof(reached_trans _ _ _ _ _ _ Body Seen)as Hit.
destruct(YbqI depth u(w2n rec)p C Init Hit Mark)as(fp&sp&Fp&Sp&Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(YbqO start depth u p M Base Depth Arena Hit Mark)]. }
exact(Yd5T input ctxt s0 k en a(memory s a)D Root ltac:(lia)Order(Tables a InA)site f args(YiP3 f Class NotBitmap)Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End QcT2.
Module QcT3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcT2 Q1n QT QN QJ Qa9N.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiP5 {F}(en:state 64 F) (ev rec:word 64):Prop:=forall a,List.In a(YbOF ev rec) ->Yd5S en a.
End QcT3.
Module QcT4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcSw QVP Qa9p Qbn Qa9N Quq QbD QQ QT Qdu Qqz Qa9q Qdj QN QJ Qab Qac Qaa Qam QaH QaM Qdx Qc2 QaEk Qaf Qak QZ QU Qbf QcY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiP6 {F}(en:state 64 F)ev rec msg cap:mapped en ->YjS ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart -> (forall site f args,YEk f=true ->Qaq.YN site f args ->YcQ Ya0 en(fun s=>root_credit s ev rec cap)site f args) ->Yea Ya0 en(fun s=>root_credit s ev rec cap)Ya0.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(Yzj Ya0 en _(fun s t=>YzM s t ev rec cap)Y02 YbQd _ _ Ya0 direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(YbQ0 _ _ _ _ _ _(proj1 M)Pure)|].
destruct(YbQc _ Store)as[->|[->| ->]].
+intros s r t At Live Run Flow;pose proof(YLH _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(Ybl s t _ _ Run))as Gl.
apply(YbOG s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
refine(YsW s t _ _ _(w2n ev+200) (path_mapped _ _ _ _ M At) (YdJ s _ ev 200(proj1(proj1 Live)))_ Run a _).
*rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*destruct InA as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact(YbPr Ya0 en ev rec cap Geo).
+intros s r t At Live Run Flow;pose proof(YLH _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YboY en s ev msg(proj1 M)Ev(Ycm en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link At)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
pose proof(Ye1 s ev 72 w(proj1(proj1 Live)) (Ycm s ev 72 Ms(proj1 Geo)ltac:(lia)eq_refl)Read)as Value.
destruct(YbS s t _ _ _ _(Ybh s _ msg(n2w 48)LocalMsg)Value Run)as(_&_&Keep).
pose proof(proj2(Ybl s t _ _ Run))as Gl;apply(YbOG s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(YiOq en ev rec a Geo Low InA))as Floor.
subst a;rewrite Yo in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund(vs&_&Lookup&_)Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(YzM s z ev rec cap(YdA _(@YhD F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r Cs Run)Fund).
Qed.
End QcT4.
Module QcT5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qqz Qbn Qcl QJ Qab QN QT QQ Qaq Qa9q Qgk Qdu QNo.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=if YbQ2 f then true else if Ynd f&&bounded_writers spatial writer_depth f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Ye9 Yl5(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:YjS ev rec[].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->YN site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->YbPz b(set_locals ls(dec_clock s))ev rec.
Local Opaque evaluate Yi guestAst.
End Calls.
End QcT5.
Module QcT6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qdu Qgk QN QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QcT2 Qab QFK Qxe Qx4.
Definition YiP7 f:=Ybp0 f||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition YiP8(p:prog 64):=match p with StoreByte a e=>Ybow a e|_=>false end.
Definition YiP9 p:=Yl5 p||YiP8 p||copy_mark p.
End QcT6.
Module QcT7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qaf QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QdR QaX QZ Qa3 Qa6 Qgm Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QoN QjL Q4f Qaa.
Definition YiPA {F}(s:state 64 F)msg:=Ybk s msg 40<=16777216 \/Yj s msg 40=panSem.Word(n2w 30000000).
Import Qwo.
Lemma YiPB {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start YhF s ->Ya s(strlit "msg")msg ->YY2 s msg/\YiPA s msg) ->reached QG.entry_call start(YrI(strlit "process_message"))last ->Ya last(strlit "msg")msg ->YiPA last msg.
Proof.
intros M Source At Msg;destruct(YeO _ _ _ _ _ _ ordinary_route_checked(proj1 M)At)as(entry&R&Steps).
pose proof(YOg _ _ _ _ _ Steps)as Earlier.
change(follows_route(Ypg++[seq_first;conditional_no])YhF entry(YrI(strlit "process_message"))last)in Steps.
destruct(YG9 _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YJ _ _(proj1 M)_ _ R)as C.
destruct(YVy entry u p C Prefix)as(Slot& ->);apply YbSA in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypy entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd61 entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold YiPA,Ybk,Yj in*;now rewrite Keep.
Qed.
End QcT7.
Module QcT8.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qbn QQ QbL Qab.
Local Opaque evaluate.
Import Quq QaI.
Import SourceSemantics.
Import QbJ.
Import list.
Import Parameters.
Import Qjm Qre QXK Qas Qfp Qao.
Theorem YiPC {F}(s t:state 64 F)parent prev msg ret:mapped s ->Y7 s ->w2n msg+176<=scratchStart ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\YjS child rec[] /\root_credit t child rec(Ybk s msg 40) /\spendable t child=Ybk s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp&fp&sp& (Hp&Fp&Sp) &Lo&High&Floor&Order&Top&Align).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj s msg 120)as[len]eqn:L;destruct(Yj s msg 40)as[reg]eqn:R;destruct(Yj s msg 48)as[bank]eqn:B.
pose proof(YHr s t parent msg fp sp len ret M Ev Msg Fp Sp Order(or_introl Gap)Fit L E)as Length.
destruct(YaxK s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)as(child&rec& -> &Ct&Kind&Et&Sep&Room&Reg&Reserve&_).
destruct(Yayl s t parent(n2w 0)msg fp sp len reg bank(ValWord child)M Empty Ev(ex_intro _ prev Cur)K Msg Fp Sp Order(or_introl Gap)Fit L Length R B E)as(c&Eq&_&_&_&Spill);injection Eq as<-.
destruct(YbQK s t _(proj1 M)ltac:(exists fp,sp;repeat split;assumption)E)as(c&Eq&Record);injection Eq as<-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f[]]]|]].
assert(Same:spendable t child=Ybk s msg 40)by(unfold spendable,Ybk;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End QcT8.
Module QcT9.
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
Import QyQ QZ QN QT QU Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qbn QQ Qaj Qab QbK Quq QaI Qaf QG.
Import SourceSemantics.
Import Qah QbJ.
Import list.
Import Parameters.
Import QG QbK Qfp Qao QbN QaI Qdj Qap QaA.
Import QhK Quq Qdu QqY QxX Qy8.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QxX Qdj QbN QcT7 QcT8 Qac Quq Qjh Qg3 Qal2 Qa3 QfS QqY.
Definition YiPD {F}(s:state 64 F)child rec gas:=YqA s child rec/\spendable s child=gas/\exists n,YAa 1 s=Some n/\gas+1<=n<=gas+2.
Lemma YiPE {F}(s:state 64 F)ev rec gas:Quq.root_credit s ev rec gas ->spendable s ev=gas ->YiPD s ev rec gas.
Proof.
intros((E&C&Chain) &Bound)Value.
assert(Tag:Yj s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _[] |- _=>inversion H end).
assert(Single:YqA s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(Ydf1 s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold Ygn;destruct(_&&_)%bool;lia.
Qed.
Theorem YiPF input ctxt s0 k s lower(fallback:Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall proc msg,lower<=clock proc ->reached QG.entry_call start Ycl proc ->Ya proc(strlit "msg")msg -> (YbQV proc msg/\YiPA proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->fallback \/exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,s) /\ source_work YF preparation u=Some work/\YjS child rec[] /\(gas<=16777216 \/gas=30000000) /\YiPD u child rec gas/\ ((YiPD s child rec gas/\work=YbA3) \/exists en fin ret j,reached preparation u Ya0 en/\YiPD en child rec gas/\evaluate(Ya0,en)=(Some(panSem.Return ret),fin) /\ source_work YF Ya0 en=Some j/\Yx s=Yx fin/\work=YbA2+j).
Proof.
intros D start Fund Time Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Ybdc start s C Site)as(x&u&en&z&ret&T&Open&Enter&Body&Kind& (msg&Msg&Arg) &Same&Back&At&Prep).
destruct(Ybda start x msg C Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as[(Operand&Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(YbQW proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybk en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,Ybk,Yj;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold Yj in Fixed;now rewrite Fixed]. }
pose proof(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeQ input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeQ input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiPC en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiPD v child rec gas).
{ intros v Eq;apply(YiPE v child rec gas(YzM z v _ _ _ Eq Credit)).
unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaD YF preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YCs u s work(YJ _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End QcT9.
Module QcTA.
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
Import QyQ QN QT Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qbn Qaj Qab QaI QG.
Import SourceSemantics.
Import QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QbN QaI Qdj Qap QaA.
Import QhK Qdu Qy8.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qdj QbN QcT8 Qa3 QcT9.
Definition YiPG {F}(cap:N)(start post:state 64 F):=exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,post) /\ source_work YF preparation u=Some work/\YjS child rec[] /\(gas<=cap) /\YiPD u child rec gas/\ ((YiPD post child rec gas/\work=YbA3) \/exists en fin ret j,reached preparation u Ya0 en/\YiPD en child rec gas/\evaluate(Ya0,en)=(Some(panSem.Return ret),fin) /\ source_work YF Ya0 en=Some j/\Yx post=Yx fin/\work=YbA2+j).
End QcTA.
Module QcTB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Quq QbD QT Qdu Qdj QN QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QcT2 Qco QG Qab Qaq.
Definition YiPH {F}(en:state 64 F)ev rec cap:= (forall site args,YN site(strlit "set_delegation")args ->YcQ Ya0 en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\ (forall site s args b ls rt,reached Ya0 en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->Yfs b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcTB.
Module QcTC.
Import Base.
Import extra.
Import QT Qag Qkh Qcl Qjd Qjt Qah QoS Qng Qo6 QbK QQ QbO QaI Qac Qbn Qgk QnL QjS Qob Qaf QJ Qab QY QN QG Qoj Qak.
Import HostMemory.
Import BBCopy Qaw Qah QqA QQ QN Qht QG.
Import Parameters SourceSemantics.
Import Qat.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qao QbJ2 QY QJ Qaq Qaf QG QbEr QQ QN QT QbEs Qac Qaw Qah Qak QE7 Q5S Qco Q1p QaI Q0o QRI QRt QcK QcT6 QZE QFK Qxe Qx4 Q6Y Qbz Qcl Qag.
Import panSem.
Import Qa9N Qbn Qcl QJ Qab QY Qaf QN QT QbD QQ Qaq Qak Qxe Qx4 Quq QbK QhK Qac Qa9p Qgk Qa9q Qdu Qa9n Qao Qqz.
Import asm.
Import Q6Y QY Qbx QzW QCS QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QRt QRI Qxe QZE QFK QcT6.
Import ffi.
Import lemmas.
Import QyQ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qbn QQ Qab QbK Quq QaI Qaf QG Qah Qak Qag Qcl Qbz Qco QbD Qaq Qa9N QbJ.
Import list.
Import QG QbK Qfp Qao QaI.
Import QhK Qdu QbD Qaq Qa9N Qa9q Qgk Qcl Qco Qbz QY Qy8 QcT8 Qac Quq Qa3 Qaw Qgq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcSw Qa9p Qbn Qa9N Quq QbD QQ QT Qdu Qqz Qa9q Qgk QN QJ Qab Qac Qaf Qak.
Import SourceSemantics.
Import QcT2 Qa9N Qco QQ QG Qab Qac QY Qah Qaw Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YiPI input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->scratchStart<=w2n addr ->forall p u g xs q loc sh,reached Ycy en p u ->YN p g xs ->YiP7 g=true ->YbpE g=false ->QJ.entry_call u g xs q loc sh ->Yfs q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold YiP7 in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(YbpF g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+exact(YbpB start u p xs q loc sh addr M Base All Call Entry Floor).
+exact(YbpD input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:Yil start(strlit "empty_trie_root")).
{ change(Yil s0(strlit "empty_trie_root"));eapply(Y3t _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(YboA start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(Ybny start M Base(Ybnz _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YJ _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybo1(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
Qed.
Definition YiPJ {F} root(start:state 64 F)ev rec:=forall site s f args b ls rt,reached root start site s ->YN site f args ->YiP7 f=true ->Q1p.hash_site site f=true ->QJ.entry_call s f args b ls rt ->YbPz b(set_locals ls(dec_clock s))ev rec.
Definition YiPK f:=checked_writer_sites YiP7 Q1p.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=if YbQ2 f then true else if Ynd f&&YiPK f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Ye9 Yl5(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:Ye9 YiP9(marked_funding 10)Ycy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiPL {F} root(start:state 64 F)ev rec:code start=Yi ->YiPJ root start ev rec ->forall site s f args b ls rt a,reached root start site s ->YN site f args ->YiPK f=true ->QJ.entry_call s f args b ls rt ->List.In a(YbOF ev rec) ->Yfs b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(YfV9 YiP7 Q1p.hash_site root start a C(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA)12 site s f args b ls rt At Here _ Enter).
unfold YiPK in Good;cbn[checked_writer_sites]in Good|-*;destruct(YiP7 f);[|exact Good].
unfold Q1p.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.
Theorem YiPM {F} root(start:state 64 F)ev rec cap:mapped start ->YjS ev rec[] ->YiPJ root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->YN site f args ->YcQ root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(YbQ2 f)eqn:Fee.
1,3:unfold YbQ2 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;first[exact(YbPm root start site args ev rec cap M Geo)|exact(YbPp root start site args ev rec cap M Geo)].
all:destruct(Ynd f&&YiPK f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(YbOH root start site f args ev rec cap(proj1 M)Active);intros s b ls rt At Enter a InA;exact(YiPL root start ev rec(proj1 M)Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(YJ _ _(proj1 M)_ _ At)as Cs.
pose proof Enter as(vs&A&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Yzj root start _(fun x y=>YzM x y ev rec cap)Yl5(marked_funding fuel) (fun p Pure=>YbQ0 root start p ev rec cap(proj1 M)Pure)IH body Good)as Keep.
apply(Keep _ _ _ Inside(YzM s(set_locals ls(dec_clock s))ev rec cap eq_refl Prior)E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YiPN {F}(start en:state 64 F)ev rec cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->YjS ev rec[] ->scratchStart<=w2n rec ->YiPJ Ycy en ev rec ->Yea Ycy en(fun s=>root_credit s ev rec cap)Ycy.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(Yzj Ycy en _(fun s t=>YzM s t ev rec cap)YiP9(marked_funding 10)_(YiPM Ycy en ev rec cap Me Geo Writers 10)Ycy marked_delegation_checked).
intros p Q;unfold YiP9 in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(YbQ0 _ _ _ _ _ _(proj1 Me)Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(YJ _ _(proj1 Me)_ _ At)as C.
apply(YbOG s t ev rec cap Live).
+exact(Yap _ _(proj1 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+exact(Yap _ _(proj2 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+intros a InA;assert(Floor:=proj1(YiOq en ev rec a Geo Low InA)).
refine(YhB(StoreByte e e0)s a C _(StoreByte e e0,s)(reached_root _ _)eq_refl r t Run).
refine(YbRH(fun _ _=>false)Ybow(fun _=>false) (StoreByte e e0)s a Header _ _ _).
*intros site u f args b ls rt Visit Here Bad;discriminate Bad.
*intros ad va u dst val Visit Bad;discriminate Bad.
*intros ad va u dst Visit Mark Dest;exact(Yboy start u ad va dst a M B Floor(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit))Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Ybox _ _ _ _ _ _ Parent eq_refl(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Copy)as ->.
refine(YbMg Ycy en _(fun x y=>YzM x y ev rec cap)None _ _ eq_refl _ s r t At Live Run Flow).
apply(YbOH Ycy en Yboj(strlit "memcpy")copy_args ev rec cap(proj1 Me)eq_refl).
intros u b ls rt Hit Enter a InA;exact(Yboz start u Yboj copy_args b ls rt a M B(proj1(YiOq en ev rec a Geo Low InA)) (reached_trans _ _ _ _ _ _ Root Hit)eq_refl(conj eq_refl eq_refl)Enter).
Qed.
  End QcTC.
Module QcTD.
Import QcSs.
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
Import QyQ Qac QcK QbQR Q1p Qea QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qbn QQ Qaa Qab Quq QaI Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcl Qbz Qco Qaq Quq Qjh QhK Qac Qdu Qao Qqz Qdj Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QOl QuA QFK Qxe QZE QaEn QWs QaEu QYK QaEx QcP Qas Qkk QbQR Q1p Qfg Q1n QcSv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiPO input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(Ya0,en))) ->YiOQ en ->YiOb start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(YF6 start en(evaluate_decls_functions _ guestAst s0 D)Depth)as(Cursor&actual&Ptr&Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as<-.
assert(Raw:forall entry,reached Ya0 en Ycy entry ->forall site s f args b ls rt,reached Ycy entry site s ->YN site f args ->YbpE f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->Yfs b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(YfVC Ycy entry b _ addr(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(YiOR input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)ltac:(lia)Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite Yo by(pose proof(proj1 Cells);lia);lia.
- apply(Yg2q start en rec _(evaluate_decls_functions _ guestAst s0 D)Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite Yo by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(YbpG input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=Yi)by exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold YEk in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(YbMq _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter)Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply YbMp in Credit.
pose proof(YJ _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya0 en YaL entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:Yj s ev 112=panSem.Word msg).
{ apply(Ybof en s ev msg site args C Value);try assumption.
apply(Yboh en ev msg Me(proj1 Root)Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yo;pose proof(proj1 Cells);lia).
assert(Ord:YgA entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(YbqO start en u q M(Yab _ _ _ D)Depth EntryArena(reached_trans _ _ _ _ _ _ Body Seen)Mark). }
destruct(YbqI en u(w2n rec)q C Init(reached_trans _ _ _ _ _ _ Body Seen)Mark)as(fp&sp&Fp&Sp&Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(YiOZ _ _ _ _ _ _ Body Run)as T;lia).
pose proof(Ybpa input ctxt s0 k entry ev msg(rec+n2w 16)%w r t D(reached_trans _ _ _ _ _ _ Depth Body)(proj1 Credit)Cells V Ext ltac:(lia)ltac:(lia) (YbqQ entry _ _(path_mapped _ _ _ _ Me Body)Ord) (Yd5T input ctxt s0 k entry(rec+n2w 16)%w(memory entry(rec+n2w 16)%w)D(reached_trans _ _ _ _ _ _ Depth Body)ltac:(lia)Ord(timed_setter_frames start entry t r(lower+1)_ Setters(reached_trans _ _ _ _ _ _ Depth Body)Run Flow End))Run Flow)as Mem.
assert(Allowed:Ynd(strlit "prepare_dispatch")=true)by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key Ynd)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yap _ _ Table(YaL,entry)Cs(YBk _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbMp;destruct Credit as(E&Cur&K);unfold YqA;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold Yj;rewrite Mem;exact K]].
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
Import Qjt Qjd Qdj Qqz QOl QuA Qhk QFK QZE Qxe Qcc Qao Qea QZ Qco Qcl Qag QQ Qah Qaw Qak QY QG QJ Qaf Qaq QN QT QaEn Qkk QcP QaEx QYK Qas Qbz Qac Qaa QcK QbQR Q1p Qfg Q1n QcCo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YiPP input ctxt initial k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(Ya0,en))) ->YiOQ en ->Yhg5 start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(YJ _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached Ya0 en q v ->YN q(strlit "set_delegation")xs ->QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/ (w2n a<w2n c/\Ydxi ev c) ->Yfs bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
assert(Id:bd=Ycy).
{ destruct Enter as(vs&_&L&_);exact(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ At)Fn L). }
subst bd;pose proof(YbI _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(YiOR input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active(proj1 Record)Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp&sp&Fp&Sp&R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite Yo by(pose proof(proj1 Cells);lia);destruct Fresh as(l&data&Below&Buffer&Header&_);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YEk in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(YhB body(set_locals ls(dec_clock s))cell Cs(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region))) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in*.
assert(Entered:reached Ya0 en YaL inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_trans _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:Yj s ev 112=panSem.Word msg).
{ apply(Ybof en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l&data&Space&Buffer&Header&_);lia).
apply(Yboh en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(Yaj _ _(proj1 active_writer_table)Ya0 en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:YgA inner cell).
{ intros q u At Mark.
pose proof(reached_trans _ _ _ _ _ _ Entered At)as Within.
split;[|exact(YbqO start en u q Map(Qaw.Yab _ _ _ D)Depth Arena Within Mark)].
destruct(YbqI en u(w2n a)q Code Order Within Mark)as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(YbpX ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !YwE in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(YiOZ _ _ _ _ _ _ Entered Run)as T;lia).
exact(YbpZ input ctxt initial k inner ev msg cell result z D Root Cur Cells Value Extent Watched Away(YbqQ inner cell _(path_mapped _ _ _ _ Me Entered)Ord) (Yd5T input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result(lower+1)cell Setters Root Run Flow End))Run Flow).
Qed.
Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI Qaa Qab QgA QfJ QmF Qa3 QpW Qbr QaR Qkn Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuA QaG Qao QbJ5 QbJ2 QbQR QY QJ Qaq Qaf QG QbEr QQ QN QT QbEs Qac Qaw Qah Qak Qdj QZ QOl QE7 QaEx Qas QBp Q5S Qco Q1p QbOe QcP Qcc Q6C QaI Qai Q93 QcK QZE Qjh QFK Qxe Qx4 Qbz Qcl Qag.
Import panSem.
Import Qa9N Qbn Qcl QJ Qab QY Qaf QN QT QQ Qaq Qak Qxe Qx4 Quq Qjh QhK Qac Qdu Qao Qqz Qdj Qcc Qaa.
Import asm.
Import Qhk QY Qah Qaw.
Import SourceSemantics Parameters.
Import QOl QuA Qxe QZE QFK.
Import ffi.
Import lemmas.
Import QyQ QZ QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qbn QQ Qaa Qab Quq QaI Qaf QG Qah Qak Qag Qcl Qbz Qco Qaq Qa9N QbJ Qea.
Import list.
Import Qas QG Qfp Qao QaI.
Import QhK QaY Qdu Qaq Qa9N Qcl Qco Qbz QY Qy8 Qdj QcT8 Qac Quq Qjh Qa3 Qai Qaw Qgq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbn Qa9N Quq QQ QT Qdu Qqz Qdj QN QJ Qab Qac Qaa Qaf Qak QZ.
Import SourceSemantics.
Import QcT2 Qa9N Qco QuA QOl Qhk QaG QQ QG Qab Qac QY Qah Qaw Qcc Qaq QcTB QcSz Qfg Qai Qas QcTC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiPQ input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiOQ en ->reached QG.entry_call start Ya0 en ->reached Ya0 en Ycy entry ->Y7 en ->YE en ev ->scratchStart<=w2n ev ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->Yek(w2n addr)(globals en) ->forall q u f xs b ls rt,reached Ycy entry q u ->YN q f xs ->YbpE f=true ->Q1p.hash_site q f=true ->QJ.entry_call u f xs b ls rt ->Yfs b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(Yf9Z en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YfzA en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfiJ input ctxt s0 k entry D At(YiON input ctxt s0 k entry ev D At Active Low(proj1 Cells) (fun v V=>YbqO start en v YwC M(Yab _ _ _ D)Depth Arena(reached_trans _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(reached_trans _ _ _ _ _ _ At Visit)as All.
assert(Matched:YfUu q=true)by exact Mark.
pose proof(Ybox _ YfUt Q93.hash_tail start u q(proj1 Q93.hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(YfV0 input ctxt s0 k u b ls rt addr D All Enter High).
- exact(Yg2s input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg2t entry(YJ _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
Theorem YiPR input ctxt s0 k lower en ev rec msg gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiOQ en ->reached QG.entry_call start Ya0 en ->lower<=clock en ->YjS ev rec[] ->scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec gas ->YiPH en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr&Gap&_);pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev&Cur&_) &_).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:Yd4 ev).
{ apply Ylw;rewrite<-(proj2 Me);apply(Ycm en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(YiOx start en lower M(Qaw.Yab _ _ _ D)U P Root Cut)as Arena.
assert(Up:forall a,List.In a(YbOF ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]| ->];rewrite Yo by lia;lia. }
assert(Body:forall site s args b ls rt,reached Ya0 en site s ->YN site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->b=Ycy/\reached Ya0 en Ycy(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(YJ _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
set(st:=set_locals ls(dec_clock s))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Top.
refine(YiPN start st ev rec gas M(Qaw.Yab _ _ _ D)Top Geo Low _ st r z(reached_root _ _) (YzM s st ev rec gas eq_refl Live)Run _).
+intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a(or_introl InA))as Ua.
destruct(YbpE f)eqn:Un.
*exact(YiPQ input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia) (Yg2q start en rec _(proj1 M)Root Cur Ua)p u f xs q loc sh Hit Call Un Mark Entry).
*assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(YiPI input ctxt s0 k st a D Top ltac:(lia)p u f xs q loc sh Hit Call Class Un Entry).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
pose proof(Up _(or_intror eq_refl))as Ua.
refine(YiOR input ctxt s0 k en _ ev msg(ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia) (Yg2q start en rec _(proj1 M)Root Cur Ua)_).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !Yo in Eq by lia;lia|]);exact Li.
Qed.
  End QcTD.
Module QcTE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QcB Qcf QaI QG Qak Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qhx Qaf QU QhK QbJ QaN Qaj QaJ.
Local Opaque Yi guestAst evaluate.
Import Lia.
Open Scope N_scope.
Lemma YiPS {F}(v z:state 64 F):child_run YbMs v YbMr z ->clock z+1<=clock v.
Proof.
intros E;unfold YbMs in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem YiPT {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Yce x ->exists s z,clock x+1<=clock s/\ reached QG.entry_call start prepared s/\evaluate(Yq9,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygd _ _ _ D P QG.entry_call start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Edge)as T1.
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Ygd _ _ _ D1 P1 QG.entry_call start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Step)as T2.
apply YbN1 in Mark;subst p;pose proof(YiPS _ _ Step)as Tick.
assert(Mem:Yx z=Yx v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(YfC a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YJ _ _ Code _ _ R)B)end. }
destruct(Ygd _ _ _ D2 P2 QG.entry_call start v YbMs Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBs _ _ _ _ Before)as T3.
apply YbN2 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[lia|auto].
Qed.
End QcTE.
