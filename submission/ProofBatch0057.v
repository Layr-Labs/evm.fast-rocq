From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0044 ProofBatch0045 ProofBatch0026 ProofBatch0041 ProofBatch0004 ProofBatch0009 ProofBatch0010 ProofBatch0005 ProofBatch0008 ProofBatch0019 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
Module Qacq.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Qacb Q77 Q2i Q7f QOm QDF QMR Q9p Qcu QFM QoG Qln.
Theorem Yd8F input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ raised rv,ended) ->Ydg ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ raised rv,last))in Eval.
destruct(YGW raised YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6w _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Yd7f input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(Ydg(Yj ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End Qacq.
Module Qlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qa9v Qbq.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(YrI YbRP(strlit "frame_new"))(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YIz {F}:@YaCz F(Yh guestFn_frame_open).
Proof. apply(YwS _(YaD5 _ _ YbRQ)_ open_preserves_arenas_check). Qed.
End Qlr.
Module QBU.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qac QQ Qai Qar QzZ QfF QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qab QiB QS8 QY Qlr QaF2 QZC QaEz Qln Qig Qgk Qaj Qdg.
Theorem YvO {F}(start x en entry:state 64 F)lower child a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya4 en ->Yx en=Yx x ->reached Ya4 en YaN entry ->w2n child<=w2n a ->YgY entry a.
Proof.
intros M B U P Rx T(Fr&Ev&rec&Cur&Gap)Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(Yd7y start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick.
pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YIz op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:YZ en).
{ exists hp,fp,sp;split;[unfold YaH;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YN _ _ C _ _ Depth)as Ce.
destruct(YHk start en C Depth)as(_&other&R&Init);rewrite G,Cur in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbrG start en u q M B Depth A Path Observer)].
destruct(YbrA en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End QBU.
Module QFz.
Import QY Qay Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QN QT Qdg QaH Qgk Qaj Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QacD Ql4 Qdg QfF Qab7 QH4 Q0L.
Definition YD1 {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=if raised then exists h last,reached YaA s Yle h/\Yj h=Yj finish/\evaluate(Yle,h)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YCo h)else Yd6t false s finish t ret.
Lemma Yd8G {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YD1 false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\reached preparation s Ya4 depth/\Yx depth=Yx s/\ evaluate(Ya4,depth)=(YdZ raised val,finish) /\YD1 raised s finish t ret/\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached YaA s(Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite Y6D,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(Yd4G s t ret C E)as(caller&last&At&Frame&Snap&Msg&Catch&Mem).
destruct(Yd4H caller last ret(YN _ _ C _ _ At)Catch)as(d&fail&exn&h&Entry&In&Throw&H&J&MsgH&Handler&Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:Yj d=Yj s)by congruence;split;[change(Yx(Yj d)=Yx s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold YCo in*;rewrite J,Snap,(f_equal(@globals _ _)H:globals h=globals fail),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(Yaz YA preparation s)as(work&W).
destruct(YDx s mid work C E W)as[(Data&_)|(d&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
+left;exists mid;auto.
+right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.
Lemma Yd8H {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YD1 false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\reached preparation s Ya4 depth/\Yx depth=Yx s/\ evaluate(Ya4,depth)=(YdZ raised val,finish) /\YD1 raised s finish t ret.
Proof.
intros C Run;destruct(Yd8G s t ret C Run)as[Skip|(raised&depth&finish&val&Prep&Path&Frame&Call&Exit&Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End QFz.
Module QxH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qace Qdg QZ Qig Qch Qap QQ Qa4 Qij QN QJ Qaf QaV.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(YHB journal_key))YaN=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yd8I {F}(en t:state 64 F)ev msg te r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word(n2w 0) ->evaluate(Ya4,en)=(r,t) ->Yah r ->FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(Yd7x en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in*.
rewrite(YbU _ _(@Yoh F _)_ dispatch_journal_check entry z _(YN _ _(proj1 M)_ _ Visit)E);exact Prior.
Qed.
End QxH.
Module Qacr.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qag Qcu QcI QbK QiB Qac Qf5 Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import QFM QY.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5.
Import asm.
Import panLang.
Import Q2D Qac Qap Qai QQ QacZ Qig Q4m QFM.
Theorem Yd8J {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg -> (forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->reached YaN en(Store a e)s ->YZW(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(YbRm en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRn a e Mark)as(i&In& ->).
rewrite(Ybj s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma Yd8K {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->reached YaN en(Store a e)s ->YbRx a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRx in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd8J en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRt a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdQ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YEB _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Definition Yd8L(a:exp 64):=match a with Op Add[Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition Yd8M(p:prog 64):=YmL p||match p with Store a e=>YbRx a e&&(Y7u p||Yd8L a)|_=>false end.
Example final_store_check:Yfm Yd8M(fun f=>bool_decide(f=strlit "compute_jumpdests"))Ygq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YVG {F}(start en s t:state 64 F)lower child msg rv a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite Yq in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:Yez Ygq s(YnW a(memory s a))Ygq).
{ refine(YAr _ _ _(YyH a(memory s a))Yd8M _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold Yd8M in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with YbRx ?dst ?val=true=>assert(Away:forall i,List.In i[104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w)end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold YnW in*;rewrite(Yd8K en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End Qacr.
Module Qacs.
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
Import QAw.
Open Scope N_scope.
Import QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiB Qdx Qap QaK Qch.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5.
Import asm.
Import panLang.
Import QacP Qap QQ Q4m QWF Qig QaK.
Definition Yd8N:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition Yd8O:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:YpI=Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode")))) (Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq Yd8N Yd8O)).
Proof. reflexivity. Qed.
Theorem Yd8P {F}(en s t:state 64 F)child msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->Yl en child 112=Word msg ->reached YaN en YpI s ->evaluate(YpI,s)=(None,t) ->Yl t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(YNv _ _ _ _ Run)as(u&A&B);destruct(YNv _ _ _ _ B)as(v&X&Y);destruct(YNv _ _ _ _ Y)as(z&Flag&Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(YbRm en v child msg Yd8N(proj1 M)Ev Dom Link One eq_refl)as Mv.
pose proof(YbRm en z child msg Yd8O(proj1 M)Ev Dom Link Two eq_refl)as Mz.
destruct(YbT v z(increment(strlit "msg")(n2w 168))(Const(n2w 1))_(n2w 1) (Ybj v _ msg _ Mv)eq_refl Flag)as(_&Written&_).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en z _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Two eq_refl val V)as(w& ->);eauto.
- exfalso;unfold Yd8O in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(Ybj z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w&V).
destruct(YbT z t(increment(strlit "msg")(n2w 104))e _ w(Ybj z _ msg _ Mz)V Target)as(_&_&Keep).
unfold Yl;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qacs.
Module Qact.
Import QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacT Qaca Qch Qap Q2D QMR Qacs Qacr.
Theorem Yd8Q input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7R copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7e input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd8P en post z child msg Me Ev Cells Link(reached_trans _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yl end_arm msg 168=Word(n2w 1))by(change(Yl(Yj end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yl;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End Qact.
Module Qacu.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import Qag Qcu QcI QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import QFM.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaG Qln QaN5.
Import asm.
Import panLang.
Import Q2D QacP Qap QQ Qln.
Import Qig Q4m QFM Qacr.
Lemma Yd8R {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->reached YaN en(Store a e)s ->YbRx a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRx in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(Yd8J en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRt a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdQ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YEB _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Lemma Yd8S child msg:Yer child ->YH child ->w2n msg+176<=scratchStart -> (forall i,List.In i[104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\ (forall i,List.In i[48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma Yd8T {F}(en:state 64 F)child msg:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->forall initial p,Y5b p=true ->forall s r t,reached YaN en p s ->YnW(child+n2w 112)%w initial s ->evaluate(p,s)=(r,t) ->YnW(child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s t r(YN _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(Yd8S child msg Cells Fr Size)as(Msg&Frame).
unfold YnW in*;rewrite(Yd8R en s t child msg(child+n2w 112)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma Yd8U {F}(en s t:state 64 F)child msg rv:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->YgY en(child+n2w 112)%w ->reached YaN en Ygq s ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->Yl t child 112=Yl s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:Yez YaN en(YnW(child+n2w 112)%w(Yl s child 112))Ygq).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(Yd8T en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbrI en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Yd8V {F}(en s t:state 64 F)child msg:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->reached YaN en YpI s ->evaluate(YpI,s)=(None,t) ->Yl t child 112=Yl s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:Yez YaN en(YnW(child+n2w 112)%w(Yl s child 112))YpI).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(Yd8T en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qacu.
Module Qacv.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT QaL.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qc9.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbj Qr7 Qbe QaL.
Import Q0d QaT QaB Qjf Qc9.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qdw Qhl Qa9 QcH Qau Qab5 QR2 Q3n.
Theorem Yd8W {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\YaV t bs tx msg fence first owns/\ forall a,YJQ owns a ->memory t a=memory s a.
Proof.
intros M K Ev(D&Slot)MsgSlot G Bs Tx Fam Fit Q Run.
destruct(Ydh s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaG warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[Yhb 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YOk:=st)in*end.
set(row:=Build_record_table 152 20 24 4).
destruct(Yd3j YOk fin bs tx msg fence first owns warm_fields row tab key(n2w 1)rv Bs Tx Fam G(or_introl eq_refl)MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group&Keep).
split;[exact Names|split].
- change(YaV(Yj t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a[(b&len&O&Cell)|High];change(memory(Yj t)a=memory s a);rewrite Outer,EndFrame,Inner.
+exact(Keep b len a O Cell).
+exact(Yd42 YOk fin tab key(n2w 1)rv M eq_refl eq_refl eq_refl(Yd43 YOk bs tx msg fence first owns warm_fields row tab G(or_introl eq_refl)MsgSlot)SetCall a High).
Qed.
End Qacv.
Module Qacw.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU QF0 Qbj QaZ Qae Qr7 Qbe QacG QaL.
Import QaT Qacv QR2 Qdw Qhl Qa9 QcH Qau QDS Qap QacQ QacG Q0d.
Theorem Yd8X {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\forall a,YJQ owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8W paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qacw.
Module Qacx.
Import QaD Qai.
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
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qdw Qb3 Q0d QacP QF0 Qhl Qaca Q77 Q2i Qig QGZ.
Theorem Yd8Y input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YO1 start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd8D input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
Theorem Yd8Z input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\YaV post bs tx msg fence first owns/\forall a,YlO dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(Yd8Y input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End Qacx.
Module Qacy.
Import QR2 QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln QR2 Qacu Qacw Qacx QW5 Q2i Qbe.
Theorem Yd8a input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 112)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child 112=Yl gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd8U en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd8V en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qacy.
Module Qacz.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qact Qacy.
Theorem Yd8b input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 112)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child 112=panSem.Word msg/\Yl ended msg 136=Yl en msg 136/\(Yl ended msg 168=panSem.Word(n2w 1) \/Yl ended msg 104=Yl en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd8a input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(Yd8Q input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)child 112=panSem.Word msg/\Yl(Yj ended)msg 136=Yl en msg 136/\(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/Yl(Yj ended)msg 104=Yl en msg 104));rewrite Final,Exit,Z;change(Yl z child 112=panSem.Word msg/\Yl z msg 136=Yl en msg 136/\(Yl z msg 168=panSem.Word(n2w 1) \/Yl z msg 104=Yl en msg 104)).
all:rewrite Child,Flag;split;[unfold Yl;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yl;apply Obs;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yl;rewrite Same;[apply Obs;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Qacz.
Module Qad0.
Import Qby QaH.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
End Qad0.
Module QVY.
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
Import QAw.
Open Scope N_scope.
Import QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QbP.
Local Opaque evaluate.
Import QaH Qck Qbb Qaf QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap Qaa.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qah QbP QiB Qac Qaa QHK QyN Q0u QZJ Qai Qgk QaQ Qck QaB QaM QBz QSS QzZ QS8 QaYl Qacf Qij QcA Qib Qae Qbb Qad QDS QaD Qbk Qzg.
Theorem Yd8c input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Yd81 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&_&_&R&Gap& (Room&_) &_&Low&_).
exists rec;rewrite(f_equal(@globals _ _)End:globals s=globals z);split;[exact R|split;lia].
Qed.
Theorem Yd8d input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->globals u=globals s/\Ydg u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbeQ start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8c input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(last&E&Data).
destruct(YXY s last rec(YN _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd3d s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold Yn in*;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(YbH _ _ _ _(YJm _ _ _ _ _ Path _ _(reached_root prepared s))).
- exact(Qbk.reached_byte_order _ _ _ _(YJm _ _ _ _ _ Path _ _(reached_root prepared s))).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End QVY.
Module Qg4.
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
Import QAw.
Open Scope N_scope.
Import QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qck Qaf QG.
Import SourceSemantics.
Import Qah QbP QiB Qac Qdx Qap QaO.
Import asm.
Import panLang.
Import Parameters.
Import QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QaN5.
Import QAw Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qah QbP QiB Qac QHK QyN Q0u QZJ Qai QaQ Qck QaM QzZ QS8 QaYl Qacf Qij Qzg QaG QfF QaO Qap QBz Qgk.
Theorem Yd8e input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YF s child/\YH child/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQu op)by(exists fp,sp;auto 7).
destruct(YbQv op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
destruct(Yd81 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ext Ev Cur K Arg Run)as(ch&rec&Ret' &Ev' &Rc&Gap&_&_&Low&_).
rewrite Ret in Ret';injection Ret' as<-.
exists c,rec;unfold YF;rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
Qed.
Theorem Y0a input ctxt s0 k lower u child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj u ->lower<=clock u ->YF u child ->exists rec,YH child/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbeP start u C Site)as(post&z&T&Ready&Store&Eq&_).
destruct(YbeQ start post C Ready)as(x&en&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Yd8e input ctxt s0 k lower en D U P At ltac:(lia))as(c&rec&E&Fr&R&Low&Gap).
destruct(Ybr _ _ _ _ Store)as(_&G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(YMm en post(YN _ _ C _ _ At)Run)as Keys.
unfold YF in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as<-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qg4.
Module Qad1.
Import QaH Qaa.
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
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QaB QcA QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qad0 Qib Qck Qap QcA.
Theorem Yd8f {F}(prior post u:state 64 F)child msg rec:code post=Yi ->globals u=globals post ->YH child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->caller_path(Ylo "frame_start")Ycj u prepared post ->dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path(Link&Flag&Code).
rewrite G in Cur;destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->Yl u msg i=Yl post msg i).
{ intros i I;unfold Yl;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
assert(K:Yl u child 112=Yl post child 112).
{ unfold Yl;rewrite<-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End Qad1.
Module Qad2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import QT QN QU QdI QEh Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd8g:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match Ywq with If g _ _=>g|_=>Const(n2w 0)end.
Lemma Yd8h {F}(s:state 64 F):FLOOKUP(locals s)(strlit "a")=Some YLQ ->evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold Yh;cbn[guestFn_u256_is_zero body].
lazymatch goal with|-evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.
rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem Yd8i {F}(s:state 64 F):code s=Yi ->eval s transfer_guard=Some(ValWord(n2w 1)) ->eval s Yd8g=Some YLQ ->exists t,evaluate(Ywq,s)=((if clock s=?0 then Some TimeOut else None),t) /\ Yx t=Yx s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn[Ywq prologue Yh guestFn_frame_prologue body evaluate_body].
change(eval s _)with(eval s transfer_guard);rewrite G;cbn[word_cmp ValWord].
rewrite(evaluate_eqn(Dec _ _ _ _));cbn[evaluate_body];unfold Yd8g,increment in V;rewrite V.
assert(Shape:bool_decide(Comb[One;One;One;One]=shape_of YLQ)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn[evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn[option.OPTION_BIND].
unfold lookup_code;cbn[code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn[option.OPTION_BIND].
lazymatch goal with|-context[if ?test then Some(Yh guestFn_u256_is_zero,_)else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yh guestFn_u256_is_zero,?en)]=>rewrite(Yd8h en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn[ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End Qad2.
Module QiX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qad2 QT QN QU Qam QdI QEh Qaj QaN QcO QaRa QQ QZ QaRZ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YiP {F}(s:state 64 F)msg:=exists flag,Yl s msg 136=panSem.Word flag/\ (flag=n2w 0 \/mem_load(Comb[One;One;One;One]) (msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some YLQ).
Lemma Yd8j {F}(s:state 64 F)msg:code s=Yi ->memaddrs s(msg+n2w 136)%w ->YiP s msg ->exists r t,evaluate(Ywq,YFh s msg)=(r,t) /\ (r=None \/r=Some TimeOut) /\Yx t=Yx s.
Proof.
intros C D(flag&Cell&Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(YFh s msg);split;[exact(YazJ s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=YFh s msg).
pose proof(YOd st _ _ flag(Ybj st(strlit "msg")msg(n2w 136)eq_refl)D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st Yd8g=Some YLQ).
{ unfold Yd8g;cbn[eval];rewrite(Ybj st(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(Yd8i st C G V)as(t&E&Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem Yd8k {F}(s t:state 64 F)ev msg r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->YiP s msg ->r<>Some Error ->evaluate(prologue,s)=(r,t) -> (r=Some TimeOut/\Yx t=Yx s) \/exists mid last,evaluate(Ywq,YFh s msg)=(None,mid) /\ Ya mid(strlit "msg")msg/\Yx mid=Yx s/\ evaluate(Yly,mid)=(r,last) /\Yx t=Yx last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(YazM s t ev msg r Ev Ptr E Good)as(D&T).
destruct(Yd8j s msg C T Quiet)as(out&mid&Prefix&Choice&Same).
pose proof(Y0w s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold Ybc,YfP in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq Ywq Yly,YFh s msg)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as<- <-;auto].
destruct(evaluate(Yly,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(Ybg(strlit "msg")Ywq eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem Yd8l {F}(s t:state 64 F)ev msg addr r:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->YiP s msg ->Yl s msg 104=panSem.Word addr ->(addr=n2w 0 \/YcbY s addr) ->r<>Some Error ->evaluate(prologue,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(Yd8k s t ev msg r(proj1 M)Ev Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:Yl mid msg 104=panSem.Word addr)by(unfold Yl;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(YcbW mid last msg r Msg Ca Dispatch).
- apply(Ycbc mid last msg addr r(YI _ _ _ _ Prefix M)Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End QiX.
Module Qad3.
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
Import QT QN QU Qa1 QkO QbX QcL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QdI QcO Qab Qa2.
Lemma Yd8m {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word(n2w 0) ->evaluate(Yly,s)=(r,t) ->Yx t=Yx s/\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(Ybj s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Yly prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazL s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as<- <-;auto. }
pose proof(YOd s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as<- <-;auto.
Qed.
Import QC2 QA9.
Theorem Yd8n {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yj entry=Yj s/\code entry=Yi/\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yx before=Yx z/\FLOOKUP(locals before)(strlit "done")=Some v) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yj handler=Yj z/\code handler=Yi/\evaluate(Y4w,handler)=(None,before))) /\ evaluate(Y8V,before)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[exact Run|split;[reflexivity|unfold set_kvar;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y4w in B2 end.
destruct(evaluate(Y4w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiM Y4w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Lemma Yd8o {F}(s t:state 64 F)ret:Ya s(strlit "done")(n2w 0) ->evaluate(Y8V,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros Done E;cbv[Y8V Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _<-;reflexivity.
Qed.
End Qad3.
Module Qad4.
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
Import QT QN QU QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ QdI Qab Qa2 QaA3 QaRa Qk9 Q1T Qa2e.
Lemma Yd8p {F}(s t:state 64 F)tag err:code s=Yi ->evaluate(Yh guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv[Yh guestFn_precompile_index panLang.body]in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,YaUd in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(zero_bytes,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as ->_;exact(YbOC(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(YbOC x eq_refl tag err _ Call)end.
Qed.
Definition Yd8q(r:option(result 64)):=match r with|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma Yd8r {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->YcbY s addr ->evaluate(YcbX,s)=(r,t) ->Yd8q r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[YcbX Yly prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbTC in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
destruct(clock s=?0)in E;[injection E as<- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
destruct out as[res|];[destruct res|];try solve[injection E as<- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as<- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as<- _;exact Logic.I.
- exfalso;eapply Yd8p;[exact(proj1 M:code entry=Yi)|exact Run].
Qed.
End Qad4.
Module Qad5.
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
Import Qaj QQ QdI QcO Qab Qa2 Qad4 QaRa Qad3 QiX.
Definition Yd8s(r:option(result 64)):=match r with|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma Yd8t {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word addr ->YcbY s addr ->evaluate(Yly,s)=(r,t) ->Yd8s r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ destruct(proj2(Yd8m s t msg r Msg Ca E))as[->| ->];exact Logic.I||reflexivity. }
pose proof(Ybj s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazL s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as<- _;exact Logic.I. }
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
pose proof(Yd8r entry u addr o M eq_refl Miss P)as Choice.
destruct o as[res|].
- injection E as<- _;destruct res;exact Logic.I||contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn Ycba)in E;cbn[Ycba Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;reflexivity||exact Logic.I.
Qed.
Definition Yd8u {F}(s:state 64 F)msg:=YiP s msg/\exists addr,Yl s msg 104=panSem.Word addr/\(addr=n2w 0 \/YcbY s addr).
Theorem Yd8v {F}(s t:state 64 F)child msg addr ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=panSem.Word msg ->YiP s msg ->Yl s msg 104=panSem.Word addr ->(addr=n2w 0 \/YcbY s addr) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(Yd8n s t ret(proj1 M)Run)as(en&z&before&last&Frame&Ce&Path&Tail&End).
assert(Data:Yx en=Yx s)by exact(f_equal(@Yx F)Frame).
assert(Map:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:Yl en child 112=panSem.Word msg)by(change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:YiP en msg)by(change(YiP(Yj en)msg);rewrite Frame;exact Quiet).
assert(Ca:Yl en msg 104=panSem.Word addr)by(change(Yl(Yj en)msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->Yx z=Yx s/\Yd8s r).
{ intros r Good Body;destruct(Yd8k en z child msg r Ce V P Q Good Body)as[(-> &Pure)|(mid&out&Pre&Msg&Pure&Dispatch&Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(YI _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:Yl mid msg 104=panSem.Word addr)by(unfold Yl;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+destruct(Yd8m mid out msg r Msg Z Dispatch)as(Keep&Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I||reflexivity].
+assert(MissMid:YcbY mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(Ycbc mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(Yd8t mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v&B&Same&Done)|(err&handler&B&_)].
- destruct(H(Some(panSem.Return v))ltac:(discriminate)B)as(Pure&Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(Yd8o before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _(proj2(H(Some(Exception(strlit "EvmErr")err))ltac:(discriminate)B))).
Qed.
End Qad5.
Module QfP.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import Qh6 QdX Qbr QQ QbQ Qaa QC2 QA9 QdI QgH Qaj Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 Q8s ProtectedGlobal QU Qad Qae QDS QaD QQ.
Import Parameters.
Definition Yd8w:=map strlit["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)Yd8w=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ypr {F}(s t:state 64 F)ev rec err rv keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)keys=true ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,Yfq ev rec a ->memory t a=memory s a).
Proof.
intros Checked M[empty Empty]Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(Ycr _ _ _ M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl s ev 64)as[reg]eqn:R;destruct(Yl s ev 192)as[spill]eqn:S;destruct(Yl s ev 184)as[spent]eqn:P.
pose proof(Yfl s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(YbU k _(YbM k 5)YnY(Checked k H)s t _(proj1 M)Run).
- exact(Yayg s t ev rec empty err reg spill spent rv(proj1 M)Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) -> (forall k,List.In k Yd8w ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,Yfq ev rec a ->memory t a=memory s a).
Proof. exact(Ypr s t ev rec err rv Yd8w handler_table_keys). Qed.
Import Qa5A QaRZ Qd8 QdI.
Lemma Yd8x {F}(s entry z:state 64 F)child r:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->YkC s child ->Yj entry=Yj s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->Yx z=Yx s.
Proof.
intros M Ev(msg&addr&Ptr&Transfer&Code&Miss)Eq Good Body.
pose proof(f_equal(@Yx F)Eq)as Mem;change(Yx entry=Yx s)in Mem.
assert(G:globals entry=globals s)by exact(f_equal snd Mem).
assert(MemEq:memory entry=memory s)by exact(f_equal fst Mem).
assert(V:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Ev).
assert(P:Yl entry child 112=panSem.Word msg)by(unfold Yl;rewrite MemEq;exact Ptr).
destruct(YazM entry z child msg r V P Body Good)as(D&A).
assert(T:Yl entry msg 136=panSem.Word(n2w 0))by(unfold Yl;rewrite MemEq;exact Transfer).
destruct(YazK entry z child msg r V D P A T Body)as(last&Dispatch&End).
assert(Z:Yl(YFh entry msg)msg 104=panSem.Word addr)by(change(memory entry(msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(YFh entry msg))by(change(mapped(Yj entry));rewrite Eq;exact M).
assert(Last:Yx last=Yx(YFh entry msg)).
{ destruct Miss as[->|[Miss|Flag]].
- exact(YcbW(YFh entry msg)last msg r eq_refl Z Dispatch).
- apply(Ycbj(YFh entry msg)last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(Ycbj(YFh entry msg)last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold Yl in*;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.
Theorem Yd8y {F}(s t:state 64 F)child rec ret keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)keys=true ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,Yfq child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ (forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\ forall a,Yfq child rec a ->memory before a=memory s a).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(Yd8x s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:empty_word st)by(unfold empty_word in*;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(Ypr st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys&Keep).
destruct(YNU st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
pose proof(f_equal(@Yx F)Res)as Before;change(Yx before=Yx u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R&K&W);destruct(YLE _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_&Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.
Theorem Yd8z {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) -> (forall k,List.In k Yd8w ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,Yfq child rec a ->memory t a=memory s a).
Proof. exact(Yd8y s t child rec ret Yd8w handler_table_keys). Qed.
Theorem Yd90 {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ydg t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(Yd8z s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
apply(Yd3d s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
- unfold Yn;rewrite Keys by(cbn;tauto);exact Hp.
- lia.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Hi;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QfP.
Module QX2.
Import QaD QaH Qai.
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
Import Qak QQ QY QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac Qak QhI QaB QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QbQ QfP Qg4 Qd8 Qbj Qck QaH QbP QaG.
Theorem Yd91 input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Ycj s(Yh guestFn_frame_start)en/\Yj en=Yj s/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj s driver head/\Yj head=Yj mid/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (YkC s child ->Ydg head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Y0a input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaG start_call Yqq s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydh s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Ycj s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycj s Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yj t=Yj back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(Ydg(Yj head)bs pl rows n bo arr tx log builder msg fence first);change(Yj head)with(Yj next);rewrite End.
assert(Empty:empty_word en)by(exact(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
exact(Yd90 en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End QX2.
Module Qpu.
Import QaD QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh QdX Qch QbQ Qby Qag QaG.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Ydg t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(Yao k helpers _(YnY,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(YEs s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold Yn;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:Yfq ev rec a).
{ change(w2n Yy)with scratchStart in Hi;destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(YczP s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End Qpu.
Module Qnw.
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
Import QT QN QU Qam QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QQ Qab Qa2 Qa2i QaA8 QaA7 Qbr QxR Qc9 QdT QN6 QOV.
Lemma Yd92 {F}(s t:state 64 F)ev base sp ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")8)=Some(ValWord base) ->Ya s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(YbUl,s)=(Some(panSem.Return ret),t) ->forall a,Ymy(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=YbUn s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in Run;destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(YMV push_address(Var Local(strlit "v"))s u None _ 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as(G&Write).
destruct(Ybr _ _ _ _ Put)as(Loc&_).
assert(SpU:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yc4 _ _ _ _ _ _ Tail)as(z&Inc&End).
destruct(YbT u z _ _ _ _(YdQ u _ ev 16 EvU) (QU.Ybj u _ sp(n2w 1)SpU)Inc)as(_&_&Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem Y2j {F}(s t:state 64 F)ev base capacity sp ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->forall a,Ymy(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp(Some(panSem.Return ret)) (Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u capacity(Some(panSem.Return ret)) (Yfl x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
assert(LoadedValue:eval y(Ybc(strlit "ev")8)=Some(ValWord base)).
{ apply(Yfl y ev 8 base Ev);[apply(Ycr s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(Yd92 y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qnw.
Module Qka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qdu Qaa.
Lemma Yrv ev i a:YH ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L&H&_)I Low E;apply(f_equal w2n)in E;rewrite Yq in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))Ynv=true.
Proof. vm_compute;reflexivity. Qed.
End Qka.
Module Qad6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qdx Qbc.
Lemma Yd93 {F}(root:prog 64)(start s:state 64 F)op:Ya s(strlit "op")op ->forall p depth leaf,Ygr op p=Some(depth,Some leaf) ->reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[Ygr]in R;try discriminate R.
- destruct(YaEK p1 p2)eqn:Cut;[injection R as _<-;exact At|].
destruct(Ygr op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+injection R as _<-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+destruct(Ygr op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(Yl2 _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(YaEI _ _ _ s Arg Test)as Guard;destruct b.
+destruct(Ygr op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 1)Guard)].
+destruct(Ygr op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _<-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s(n2w 0)Guard)].
- injection R as _<-;exact At.
- injection R as _<-;exact At.
Qed.
End Qad6.
Module Qfx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbf Qaj Qdx QbK QaV Qaq Qaf Qgu Qad6 Qak Qbc.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=if boundary f then true else match fuel with O=>false|S n=>match FLOOKUP Yi f with Some(_,(body,_))=>Yeo(effect_function boundary n)body|None=>false end end.
Definition Yyl boundary fuel op:=match Ygr op dispatcher with|Some(_,Some p)=>Yeo(effect_function boundary fuel)p|_=>false end.
Local Opaque Yi guestAst dispatcher arithmetic_reader arithmetic_read_only Yfm evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis M:mapped start.
Lemma Yqm fuel:forall site f args,effect_function boundary fuel f=true ->YJ site f args ->YcR root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(YvW root start P transfer _ IH M b Check _ r t Inside(transfer x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Px)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem Yd94 fuel op s t r:Yyl boundary fuel op=true ->Ya s(strlit "op")op ->reached root start dispatcher s ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(Yd93 root start s op Arg dispatcher j p R At)as Site.
destruct(Yl2 _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
apply(YvW root start P transfer _(Yqm fuel)M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End opcode_effects.
End Qfx.
Module Qfa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby ProtectedGlobal.
Import QZ Qir QfR.
Definition YcN f:=Ydz Yd3m f||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "stack_push").
Definition Yd95 {F}(s:state 64 F)ev:=exists base sp cap fp top,Yl s ev 8=panSem.Word base/\Yl s ev 16=panSem.Word sp/\Yl s ev 232=panSem.Word cap/\w2n sp<=w2n cap/\0<w2n cap<=1024/\ scratchStart<=w2n base/\w2n base+32*w2n cap<dimword 64/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top.
Lemma YFr {F}(s:state 64 F)args b ls rt:code s=Yi ->QJ.entry_call s(strlit "stack_push")args b ls rt ->b=Yh guestFn_stack_push/\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs&_&L&_).
assert(D:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",YhN)],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool eqn:Accept in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(YGR v(eq_sym Shape))as(a&b&c&d& ->).
intros val V;injection V as<-;reflexivity.
Qed.
End Qfa.
Module Qnh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Definition Yd96:=List.map strlit["ev";"cur_cont";"evm_empty"].
Local Opaque dispatcher evaluate Yi.
End Qnh.
Module QJ6.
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
Import QT QN QU Qam QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields QkU QaC.
Import alignment.
Import QQ Qab Qa2 Qa2i QaA8 QaA7 QxR Qix Qeu Ql3 QaZ Qbe QaK QaAD QkU QaC.
Import Parameters.
Import QaG Qka QYh.
Definition Yd97 {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma Yd98 {F}(s t:state 64 F)ev ns sp cap:mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(YbUq,s)=(None,t) ->Yd97 s t/\YF t ev/\Yl t ev 8=panSem.Word ns/\locals t=locals s/\Yl t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&Base&Size).
destruct(Qix.copy_call_range s u(Var Local(strlit "ns")) (Ybc(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUs _ _ _ Sp)ltac:(change(dimword 64)with 18446744073709551616;lia)Fit Copy)as(Loc&Around).
pose proof(globals_check_sound _ YC2 YbUp eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbT _ _ _ _ _ _(YdQ u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybr _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybr _ _ _ _ Size)as(Lt&Gt).
split;[intros a Small;rewrite Z,B by(apply Yrv;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yl;rewrite Z;[exact New|intro E;apply YdI in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem Yd99 {F}(s t:state 64 F)ev sp capacity fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->evaluate(YbUu,s)=(None,t) ->Yd97 s t/\YF t ev/\locals t=locals s/\exists base,Yl t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yl t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUv _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUs _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YzG bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yp9 bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YI _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(Yd98 x z ev ns sp capacity Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcX;cbn[locals set_locals];rewrite Loc;apply YbUw|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcX s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QJ6.
Module QEN.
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
Import QT QN QU Qam QkO QbX QcL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields QaC.
Import alignment.
Import Qaj QQ Qab Qa2 Qa2i QaA8 QaA7 Qbr QxR Qc9 QaZ Qbe QaC.
Import Parameters.
Import QaG Qka QYh QTL Qrf QZG QJ6 QOV Qnw QcL.
Lemma Yd9A {F} (s t:state 64 F)ev sp cap fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->evaluate(YbV2,s)=(None,t) ->Yd97 s t/\YF t ev/\locals t=locals s/\exists base,Yl t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*YBe cap<=w2n top/\Yl t ev 232=panSem.Word(n2w(YBe cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbV2 evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbV1 YbUu,x)with(o,u)=>(o,YcX s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbV1 YbUu,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya5 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbV3 x y size eq_refl Fit Clamp)as Y.
set(n:=YBe cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,YBe;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yx y=Yx s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,YBe;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(Yd99 y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,YBe;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcX;cbn[set_locals locals];rewrite Lu,Loc;apply YbUw|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem Yd9B {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Yd97 s t/\(w2n top<=w2n ev ->exists base,Yl t ev 8=panSem.Word base/\Yl t ev 16=panSem.Word(sp+n2w 1)%w/\Yl t ev 232=panSem.Word(n2w(YBe cap)) /\scratchStart<=w2n base/\w2n base+32*YBe cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp _(Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u cap _(Yfl x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbV6 YbV7,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbV6,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbV8 y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(YiM YbV2 eq_refl y v _ R). }
rename Body into After.
destruct(Yd9A y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbV8 y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbV9 mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YI _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ybc(strlit "ev")8)=Some(ValWord ns))by(apply(Yfl mid ev 8 ns Em);[apply(Ycr mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(Yd92 mid v ev ns sp ret Em Read Sm ltac:(unfold YBe in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(Yrv ev 16 a Fr ltac:(lia)ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbV5 mid v ev ns sp(n2w(YBe cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold YBe;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yl in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem Yd9C {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Yd97 s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(Yd9B s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End QEN.
Module Qes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QZ Qfa Qaa Qaj Qhi QZG Qrf QOV Qbr Qc9.
Definition Yhs {F}(s:state 64 F)ev:=exists base sp cap fp top,Yl s ev 8=panSem.Word base/\Yl s ev 16=panSem.Word sp/\Yl s ev 232=panSem.Word cap/\ w2n sp<=w2n cap/\0<w2n cap<=1024/\scratchStart<=w2n base/\w2n base+32*w2n cap<=w2n ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n ev.
Lemma Yd9D {F}(s:state 64 F)ev:Yhs s ev ->Yd95 s ev.
Proof.
intros(b&h&cap&fp&top&B&H&C&Size&Limit&Floor&Gap&T&Fp&Low&Order&_).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma Yd9E {F}(s t:state 64 F)ev:Yx t=Yx s ->Yhs s ev ->Yhs t ev.
Proof.
intros E(b&h&cap&fp&top&Facts);exists b,h,cap,fp,top;unfold Yl in*;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma Yd9F {F}(s t:state 64 F)ev base sp cap fp top rv:mapped s ->YH ev ->YF s ev ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Yhs t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp _(Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u cap _(Yfl x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbV6 YbV7,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(YbVH y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YbV5 y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(YbV9 y v sp _(proj1 K)ltac:(lia)Body))as(Gl&New&Capacity&Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold Yl in*;rewrite Mem,Globals,Gl.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End Qes.
Module QVB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import asm.
Import panLang.
Import Qam Qa3.
Import lemmas.
Import QbM.
Definition Yd9G(r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition Yd9H(p:prog 64):=forall F(s:state 64 F),code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->let '(r,t):=evaluate(p,s)in Yd9G r/\Yj t=Yj s.
Local Opaque Yi evaluate.
Lemma Yd9I:Yd9H(Yh guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[Yh guestFn_stack_pop body evaluate_body].
lazymatch goal with|-context[eval s ?e]=>change(eval s e)with(eval s(Ybc(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I||reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with|-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];split;exact I||reflexivity.
Qed.
Definition Yd9J(p:prog 64):=match p with DecCall _ _ f[]_=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma Yd9K p:Yd9J p=true ->Yd9H p.
Proof.
unfold Yd9J;destruct p;try(intro Bad;discriminate Bad).
lazymatch goal with|-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yh guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(Yd9I F en C Empty)as Out.
destruct(evaluate(Yh guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _)_=>match FLOOKUP Yi f with Some(_,(b,_))=>Yd9J b|_=>false end|_=>false end.
Lemma Yd9L p:pop_leaf p=true ->Yd9H p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _*option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve[intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP Yi ?fn]=>destruct(FLOOKUP Yi fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I||reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_&&_)%bool;[|split;exact I||reflexivity];destruct(clock st=?0);[split;exact I||reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Yd9K b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No&Same);try contradiction No;split;exact I||exact Same.
Qed.
Definition Yd9M op:=match Ygr op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem Yd9N {F}(s t:state 64 F)op r:Yd9M op=true ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yd9G r/\Yj t=Yj s.
Proof.
intros Check Arg C Empty Run;unfold Yd9M in Check;destruct(Ygr op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(Yl2 _ _ _ R s Arg)as(_&Route&_);rewrite Route in Run.
pose proof(Yd9L p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End QVB.
Module QlK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf Qa4 QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby ProtectedGlobal.
Import Qfa Qnh.
Definition Y5d:=Yd3m++List.map strlit["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)Y5d)Yd96=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YCc f:YcN f=true ->List.In f Y5d.
Proof.
unfold YcN,Y5d;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(Ync _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End QlK.
Module Qm7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam Qfh Qmy QnV QZ QaV Qaa Qhi QEN QTL Qbr Qc9.
Import lemmas.
Import Qes Qa7 QVB.
Lemma Yd9O {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yhs t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+exact(Yd9F s t ev base sp cap fp top rv M Fr Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(proj2(Yd9B s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)Top)as(ns&Ptr&Height&Cap&Low' &Span&Lo' &Hi' &Order').
exists ns,(sp+n2w 1)%w,(n2w(YBe cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold YBe;change(dimword 64)with 18446744073709551616;lia).
unfold YBe in*;repeat first[assumption|split|lia].
*destruct(YbVC s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base&sp&cap&fp&top&_&S&C&Size&Limit&_).
destruct(YSB s t ev sp cap ex M Fr Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
exact(Yd9E s t ev Eq Live).
Qed.
Lemma Yd9P {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yhs t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top).
assert(Read:eval s(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl s ev 16 sp Ev);[apply(Ycr s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(Yd9I F s(proj1 M)Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite<-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(YGT s t ev sp rv Ev Read Run)as(Gl&Height&Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold Yl;rewrite Rest;[exact B|intro E;apply YdI in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold Yl;rewrite Rest;[exact C|intro E;apply YdI in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(Yd9E s t ev(YR8 s t tag ex(proj1 M)Run)Live).
Qed.
End Qm7.
Module Qob.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf Qa4 QbI QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import QZ Qes Qa7.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)Yd3m)(List.map strlit["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd9Q {F}(s t:state 64 F)f args p ls rt ev r:Ydz Yd3m f=true ->mapped s ->YF s ev ->Yhs s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yhs t ev.
Proof.
intros Name M Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Enter Run.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Yx9 _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i).
{ intros i In;assert(Away:forall j,List.In j Yd3l ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply YdI in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YDT p en ev _ _ _(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en _(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(YbM k 5 f((proj1(forallb_forall _ _))Q f(Ync _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qob.
Module QCU.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK Qma Qag Qcu.
Example prelude_active_pointers:keeps_key(strlit "ev")YnL Yf5=true/\keeps_key(strlit "cur_cont")YnL Yf5=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QJ.
Lemma Yd9R {F} fn args p(s t:state 64 F)out vs pc ls sh value u:evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Call _ _ _))in Run|- *;cbn[evaluate_body]in Run|- *;rewrite A,L in Run|- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run|- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End QCU.
Module Qrv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QEM Qap Qx4 QpM.
Open Scope N_scope.
  Definition Yd9S(e:exp 64):bool:=match e with|panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true|_=>false end.
Lemma Yd9T {F}(s:state 64 F)e v:Yd9S e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[Yd9S];intros S E;try discriminate S;cbn[eval]in E.
- injection E as<-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn[ValWord mem_load mem_load_f]in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as<-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as<-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
- injection E as<-;eexists;reflexivity.
Qed.
Definition Ykr(e:exp 64):option(word 64):=match e with|Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev")then Some k else None|_=>None end.
Lemma Yd9U {F}(s:state 64 F)e k ev dst:Ykr e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn[Ykr]in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as<-.
rewrite(YcMh s _ _ w G)in E;injection E as<-;rewrite n2w_w2n;reflexivity.
Qed.
  Section Sites.
Context {F:Type}.
    End Sites.
End Qrv.
Module Qad7.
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
Import QN QJ Qaf QbI.
Open Scope N_scope.
  Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma Yd9V sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with|Dec v sh _ b=>(v,sh)::body_decls b|DecCall v sh _ _ b=>(v,sh)::body_decls b|Seq a b|If _ a b=>body_decls a++body_decls b|While _ b=>body_decls b|Call(Some(_,Some(_,(_,h))))_ _=>body_decls h|_=>[]end.
Definition all_decls:list(varname*shape):=List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition Yd9W:list varname:=Eval vm_compute in map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition Yd9X(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))Yd9W).
Definition Yd9Y(v:varname)(sh:shape):bool:=negb(Yd9X v) ||is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with|Dec v sh _ b=>Yd9Y v sh&&decls_ok b|DecCall v sh _ _ b=>Yd9Y v sh&&decls_ok b|Seq a b|If _ a b=>decls_ok a&&decls_ok b|While _ b=>decls_ok b|Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h|_=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=decls_ok(fst(snd(snd d))) &&forallb(fun ps=>Yd9Y(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd9Z v sh:Yd9Y v sh=true ->Yd9X v=true ->sh=One.
Proof. unfold Yd9Y;intros D W;rewrite W in D;cbn in D;exact(Yd9V _ D). Qed.
Lemma guest_table_in f d:FLOOKUP Yi f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold Yi at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma Yd9a f d:FLOOKUP Yi f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
  Definition wl_map(m:fmap varname(v 64)):=forall x v,Yd9X x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma Yd9b:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma Yd9c m x v:wl_map m ->(Yd9X x=true ->shape_of v=One) ->wl_map(m|+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as<-;exact(S N)|exact(W y w N L)].
Qed.
Lemma Yd9d m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m|+ (x,v)).
Proof. intros W L S;apply(Yd9c m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma Yd9e m x o:wl_map m ->(forall v,o=Some v ->Yd9X x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn[res_var].
- exact(Yd9c m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w/\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn[MAP ZIP]in I;destruct I as[E|I];[injection E as<- <-;left;cbn in*;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma Yd9f {F}(s:state 64 F)f vs b ls rt:code s=Yi ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls/\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
pose proof(Yd9a f _ T)as Ok;unfold function_ok in Ok;cbn[fst snd]in Ok.
apply Bool.andb_true_iff in Ok as(Body&Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(Yd9Z _ _(Params _ In_)N).
Qed.
Local Opaque evaluate Yi.
Lemma Yd9g {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn[decls_ok]in Q;repeat match type of Q with(_&&_)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;try assumption;try(destruct(negb _);assumption);try match goal with H:entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);exact(proj2(Yd9f _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact Yd9b| (unfold word_locals;cbn[set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];apply Yd9c;[exact W|intros;reflexivity])].
Lemma Yd9h {F}(x:prog 64*state 64 F):code(snd x)=Yi ->decls_ok(fst x)=true ->word_locals(snd x) ->forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(YPw _ _ _ _ Step) (YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(Yd9g _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact W.
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(D&_).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(Yd9c(locals st)x val W);intros N;rewrite<-S;exact(Yd9Z _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(Yd9e(locals u)x _ Du);intros w L N;exact(W x w N L).
-   destruct(eval st e)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(Yd9d _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as<- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as<- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as<- <-;exact W];injection E as<- <-.
destruct(valid_local _ _ _ Valid)as(w&L&Sh);exact(Yd9d _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;exact W.
-   destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as<- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact Yd9b|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as<- <-;exact W.
- injection E as<- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact Yd9b|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(Yd9f st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;first[exact D|exact Yd9b]].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;first[exact D|exact Yd9b|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as<- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w&Lw&Sh);exact(Yd9d _ _ _ _ W Lw Sh).
+destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as<- <-;exact Yd9b].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact Yd9b].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w&Lw&Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(Yd9d _ _ _ _ W Lw Shw)_ _ E).
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(Dk&_).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as<- <-;exact Yd9b|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(Yd9f st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as<- <-;first[exact D|exact Yd9b]].
destruct(_&&_)%bool eqn:Shp;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(Yd9c(locals st)x val W);intros N;rewrite S;exact(Yd9Z _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(Yd9e(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
-   destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as<- <-;wl_close W.
- injection E as<- <-;exact W.
Qed.
  Theorem Yd9i {F} root(start:state 64 F)p s:code start=Yi ->decls_ok root=true ->word_locals start ->reached root start p s ->word_locals s/\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws&Qp);pose proof(YN _ _ C _ _ Path)as Cs;split;[|exact(Yd9g _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(Yd9c(locals s)x val Ws);intros N;rewrite<-H0;exact(Yd9Z _ _ D N).
- exact Ws.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(Q1&_);exact(Yd9h(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs&_&L&_);exact(proj1(Yd9f s _ vs body ls rt Cs L)).
- destruct H as(vs&_&L&_);exact(proj1(Yd9f s _ vs body ls rt Cs L)).
- exact Ws.
- exact(Yd9h(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w&Lw&Sh);exact(Yd9d _ _ _ _ Ws Lw Sh).
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D&_).
apply(Yd9c(locals s)key val Ws);intros N;rewrite H1;exact(Yd9Z _ _ D N).
Qed.
  Lemma Yd9j {F}(s:state 64 F)x v:word_locals s ->Yd9X x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn[eval]in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End Qad7.
Module Qad8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QEM Qap Qx4 QpM Qrv Qad7.
Open Scope N_scope.
Open Scope N_scope.
  Definition word_value(e:exp 64):bool:=Yd9S e||match e with Var Local x=>Yd9X x|_=>false end.
Lemma Yd9k {F}(u:state 64 F)e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(Yd9T u e v S E)as(w& ->);reflexivity.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate L.
destruct(Yd9j u x v W L E)as(w& ->);reflexivity.
Qed.
Section Sites.
Context {F:Type}.
End Sites.
End Qad8.
Module Qs1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QEM Qap Qx4 QpM Qrv Qad7 Qs9.
Open Scope N_scope.
  Definition Yd9l(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition Yd9m:list varname:=Eval vm_compute in map fst(List.filter(fun d=>negb(Yd9l(snd d)))Qs9.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x)then(y,N.max m n)::r else(y,m)::add_bound x n r end.
Definition Yd9n:list(varname*N):=Eval vm_compute in List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)Qs9.all_decls[].
Definition Yd9o(x:varname):option N:=if existsb(fun n=>bool_decide(n=x))Yd9m then None else match List.find(fun p=>bool_decide(fst p=x))Yd9n with Some(_,n)=>Some n|None=>None end.
Definition YpF(x:varname)(sh:shape):bool:=match Yd9o x with|None=>true|Some b=>Yd9l sh&& (size_of_shape sh<=?b)end.
Example guest_sizes_good:forallb(YcMp YpF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn[LENGTH length];rewrite IH;lia]. Qed.
Lemma Yd9p {F}(s:state 64 F)x b v:Yth YpF s ->Yd9o x=Some b ->eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;pose proof(W x v E)as G;unfold YpF in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf&Le);apply N.leb_le in Le.
rewrite<-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if Yd9S e then Some 1 else match e with Var Local x=>Yd9o x|_=>None end.
Lemma Yd9q {F}(u:state 64 F)e n v:Yth YpF u ->value_bound e=Some n ->eval u e=Some v ->N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(Yd9S e)eqn:S.
- injection B as<-;destruct(Yd9T u e v S E)as(w& ->);cbn;lia.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(Yd9p u x n v W B E).
Qed.
Section Sites.
Context {F:Type}.
  End Sites.
End Qs1.
Module Qvt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QEM Qap Qx4 QpM Qrv Qad7 Qs9 Qs1.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yd9r {F} root(start:state 64 F)p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->exists v,FLOOKUP(globals s)n=Some v/\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v&Gs&Sv);destruct Step;try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0&Gw&Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma Yd9s(vs:list(v 64))k d:(k<length vs)%nat -> (length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn[List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn[nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma Yd9t {F}(s:state 64 F)x i b v:Yth YpF s ->Yd9o x=Some b ->eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as<-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(Yd9p s x b _ W B);cbn[eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn[flatten]in Whole;pose proof(Yd9s vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition Yd9u(e:exp 64):option N:=match value_bound e with Some n=>Some n|None=>match e with RField _(Var Local x)=>Yd9o x|Var Global g=>if bool_decide(g=strlit "evm_empty")then Some 1 else None|_=>None end end.
Definition Yd9v(dst value:exp 64):bool:=match Ykr dst,Yd9u value with|Some k,Some n=>w2n k+8*n<=?280|_,_=>false end.
Definition YNO {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v/\shape_of v=One.
Lemma Yd9w {F}(u:state 64 F)e n v:Yth YpF u ->YNO u ->Yd9u e=Some n ->eval u e=Some v ->N.of_nat(length(flatten v))<=n.
Proof.
unfold Yd9u;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as<-;exact(Yd9q u e _ v W Vb E).
- destruct e as[| []x| |i e| | | | | | | | | | | | ];try discriminate B.
+destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as<-.
destruct Em as(w&Gw&Sw);cbn[eval]in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(Yd9t u x i n v W B E).
Qed.
Section Sites.
Context {F:Type}.
  End Sites.
End Qvt.
Module QC9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QcI QEM QY Qap Qx4 QpM Qad7 Qs9 Qvt Qaq.
Open Scope N_scope.
  Definition residual_stores {F} root(start:state 64 F):= (forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->Yd9v dst_e val_e=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YcMZ rec ev a ->misses_words a dst(flatten v)) /\ (forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YcMZ rec ev a ->a<>byte_align dst).
    Lemma YVo {F} root(start st:state 64 F)p f args pc ls sh:reached root start p st ->YJ p f args ->QJ.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End QC9.
Module QIy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qag QEM Qap Qx4 QpM Qeh Qad7 Qs9.
Open Scope N_scope.
  Definition Y1w(p:prog 64):bool:=keeps_key(strlit "ev")neutral p&&keeps_key(strlit "cur_cont")neutral p.
End QIy.
Module Q8n.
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
Import QT QN QU Qa1 QkO QbX.
Open Scope N_scope.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY QAd Qad.
Import Parameters.
Local Opaque evaluate Yi.
  Theorem Yd9x {F}(s t:state 64 F)fp sp val:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->exists q,w2n q<=w2n sp/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y6Y in First;[|exact C];destruct First as(Test&Next).
destruct(YQu _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yac fp n))by(unfold Yac;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y6Y in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YQu _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(Yavm _ _ _ fp(Yac fp n)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&_&G);exists(Yac fp n);split;[exact Cap|].
cbn[globals set_locals];exact G.
Qed.
End Q8n.
Module Qqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf Qce QmR Qwg QaF0 QwL ProtectedGlobal Qsb QcS QkU QaA Qbt QnH QBW Qk0 Qav.
Import QbI QaI QZz Qlc QiZ Qeh Q8n.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YFp(p:prog 64):bool:=match p with|Call _ f args|DecCall _ _ f args _=>Ybqy f args||bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release") |_=>false end.
Example neutral_sp_safe:forallb(YaD YFp neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yd9y(p:prog 64):bool:=match p with|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(YaD Yd9y Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site YFp neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:YrL root.
Lemma Yd9z(s:state 64 F)p args:reached root en p s ->YJ p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(YaR YFp neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YFp]in Good;apply Bool.orb_false_iff in Good as(G&_);unfold Ybqy in G;rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;apply Bool.negb_false_iff in G;destruct args as[|x[|y tail]];try discriminate G;destruct x;try discriminate G;match goal with k:varkind|-_=>destruct k end;try discriminate G;unfold YbM7 in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma YdA0(s:state 64 F)p args:reached root en p s ->YJ p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(YaR YFp neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[YFp]in Good;apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma YdA1(s:state 64 F)p args:reached root en p s ->YJ p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(YaR YFp neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[YFp]in Good;apply Bool.orb_false_iff in Good as(_&G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition YdA2:=forall st shape tail,reached root en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->YeK cap(globals st).
Hypothesis Prior:YdA2.
Lemma YdA3 p s q u:reached root en p s ->YbLx p s q u ->Y1y(YeK cap)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YN _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLy in Ex;rewrite D in Ex;pose proof(Yb2r _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybr2 cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaze in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YKZ)by(right;exact K).
exact(Yazc 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(YdA1 s p args Site Here).
- apply(Ybr2 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yuj _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Ybr2 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yuj _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yed _ _ _ _ _ _ _ _ YAx Look)as(n&_&N& ->).
destruct(YzG n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(Yp9 n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yed _ _ _ _ _ _ _ _ QaA.release_lookup Look)as(w& -> &W& ->).
pose proof(Yd9z s p args Site Here)as ->.
destruct(YbMO root en s p _ ls sh w Code RootLive Site Here Enter W)as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCq _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)Y1x=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct Ord as(fp&sp&Fg&Sg&O).
destruct(Yd9x(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q&Qle&G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(YdA0 s p args Site Here).
Qed.
Lemma YdA4 x:reached root en(fst x)(snd x) ->YrL(fst x) ->Y1y(YeK cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLn YKZ(YeK cap)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Ybr2;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YPw _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(YdA3 _ _ _ _ Site Writer).
Qed.
Lemma YdA5 p s q u:reached root en p s ->YrL p ->child_run p s q u ->Y1y(YeK cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YdA4(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YdA3 _ _ _ _ Site W).
Qed.
Lemma YdA6 p s q u:reached root en p s ->YrL p ->YeK cap(globals s) ->child_run p s q u ->lower<=clock u ->YeK cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(YdA5 _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdA5 _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdA5 _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdA5 _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YdA7(observe:prog 64->bool):forallb(YaD observe Ynx)(functions guestAst)=true ->YeK cap(globals en) ->forall p s,reached root en p s ->observe p=true ->lower<=clock s ->YeK cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(YrL p/\(lower<=clock s ->YeK cap(globals s))) \/excludes_site observe Ynx p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Quiet].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(YdA6 _ _ _ _ Path Safe(Range ltac:(pose proof(YBG _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeI observe Ynx Closed _ _ _ _ _ _ C Enter(YbM2 f In)).
+right;exact(Yy5 observe Ynx Closed _ _ _ _ C H Quiet). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaR _ _ Closed p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
Theorem YdA8:YeK cap(globals en) ->forall p s,reached root en p s ->Yd9y p=true ->lower<=clock s ->YeK cap(globals s).
Proof. exact(YdA7 Yd9y cap_observer_excluded). Qed.
End Cap.
Theorem YdA9 {F} root(en s:state 64 F)cap p:code en=Yi ->excludes_site YFp neutral root=true ->check_live false root=true ->YrL root ->YeK cap(globals en) ->reached root en p s ->Yd9y p=true ->YeK cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YdA8 root en C Ex Lv Sf cap(clock s)_ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(Yas _ _ _ _ Visit);lia.
Qed.
Theorem YdAA {F} root(en s:state 64 F)cap p(observe:prog 64->bool):forallb(YaD observe Ynx)(functions guestAst)=true ->code en=Yi ->excludes_site YFp neutral root=true ->check_live false root=true ->YrL root ->YeK cap(globals en) ->reached root en p s ->observe p=true ->YeK cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(YdA7 root en C Ex Lv Sf cap(clock s)_ observe Closed Init p s Path Mark(N.le_refl _)).
intros st sh tail Visit Earlier.
exact(YdA9 root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
  Theorem Y2Q {F} root(en t:state 64 F)cap r:code en=Yi ->excludes_site YFp neutral root=true ->check_live false root=true ->YrL root ->YeK cap(globals en) ->evaluate(root,en)=(r,t) ->Yb2c r ->YeK cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(YdA4 root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(YdA9 root en st cap _ C Ex Lv Sf Init Visit ltac:(cbn[Yd9y];apply bool_decide_spec;reflexivity)).
Qed.
End Qqa.
Module QEg.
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
Import SourceSemantics Parameters.
Import QT QN QZ Qap Qx4 QpM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:= |marked_base ev:w2n base+104<=w2n ev ->YH ev ->Yl s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev|marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->YH ev ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 16=panSem.Word kind ->kind<>n2w 0 ->Yl s rec 48=panSem.Word m48 ->Yl s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition Yx3 {F}(s:state 64 F)base oev ocont rec ev:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ marked_chain s base rec ev/\Yl s base 0=panSem.Word oev/\Yl s base 8=panSem.Word ocont.
Definition YNa(rec ev a:word 64):=YcMZ rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma YdAB {F}(s:state 64 F)base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma YdAC {F}(s:state 64 F)base oev ocont rec ev:Yx3 s base oev ocont rec ev ->YcMY s base oev ocont rec ev.
Proof. intros(Ev&Cc&Ch&O0&O8);exact(conj Ev(conj Cc(conj(YdAB s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma YdAD {F}(s t:state 64 F)base rec ev:marked_chain s base rec ev -> (forall a,YNa rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold Yl in*;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->Yl t rec k=Yl s rec k).
{ intros k Kk;unfold Yl;apply Keep;unfold YNa,YcMZ;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(YcMa s base prev parent(YdAB s base prev parent Tail))as(Bp&_);lia.
Qed.
Lemma YdAE {F}(s t:state 64 F)base oev ocont rec ev:Yx3 s base oev ocont rec ev -> (forall a,YNa rec ev a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->Yx3 t base oev ocont rec ev.
Proof.
intros(Ev&Cc&Chain&O0&O8)Keep Et Ct.
pose proof(YdAB s base rec ev Chain)as Fc.
destruct(YcMa s base rec ev Fc)as(B&R).
assert(Base:forall k,k<=16 ->Yl t base k=Yl s base k).
{ intros k Kk;unfold Yl;apply Keep;left;destruct(YcMb s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(YcMd s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(YdAD s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma YMq {F}(s t:state 64 F)base oev ocont rec ev:memory t=memory s ->globals t=globals s ->Yx3 s base oev ocont rec ev ->Yx3 t base oev ocont rec ev.
Proof.
intros M G P;apply(YdAE s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
  Lemma YdAF(rec ev a:word 64):w2n rec+104<=w2n ev ->YNa rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End QEg.
Module QJx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QcI Qaf QbI Qag Qav QEM QY QZ Qap Qx4 QpM Qeh Qrv Qs9 Qs1 Qvt QIy QEg QU QEV.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition mark_store(p:prog 64):bool:=match p with|panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) ||bool_decide(k=n2w 56)) |_=>false end.
Example neutral_no_mark_store:forallb(YaD mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdAG {F} root(start:state 64 F):= (forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->Yd9v dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YNa rec ev a ->misses_words a dst(flatten v)) /\ (forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YNa rec ev a ->a<>byte_align dst).
Lemma YdAH {F}(u:state 64 F)dst_e val_e(rec ev dst:word 64)v(a:word 64):Yth YpF u ->YNO u ->Yd9v dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold Yd9v;destruct(Ykr dst_e)as[k|]eqn:O;[|discriminate];destruct(Yd9u val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(Yd9U u dst_e k ev dst O Ev D).
pose proof(Yd9w u val_e n v W Em Nb V)as Len.
apply(YcMo ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem YdAI {F} root(start s t:state 64 F)p r base oev ocont rec ev:code start=Yi ->YqZ root=true ->reached root start p s ->Y1w p=true ->decls_good YpF p=true ->excludes_site mark_store neutral p=true ->Yth YpF s ->YNO s ->Yx3 s base oev ocont rec ev ->YdAG root start ->evaluate(p,s)=(r,t) ->Yx3 t base oev ocont rec ev/\(forall a,YNa rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&Kcc).
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&Cc&Chain&_);destruct(YcMa s base rec ev(YdAB s base rec ev Chain))as(B&R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(Yaf(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|rewrite(proj2(Yaf(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,YNa rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(YcMR p s a 0 Cs _(p,s)(reached_root _ _)(Y6i _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu&Cu).
destruct(Yd9v e value)eqn:G.
*destruct Em as(w&Gw&Sw).
assert(Es:YNO u).
{ destruct(Yd9r p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdAH u e value rec ev dst v a(proj1(YcMy YpF guest_sizes_good p s _ u Cs Dg Gl Path))Es G Eu R B D V(YdAF rec ev a B Cell)).
*pose proof(YaR mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(reached_trans _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu&Cu).
exact(Resb e value u dst rec ev(reached_trans _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(YdAE s t base oev ocont rec ev Placed Keep).
- exact(Yao(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(Yao(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
  Theorem YdAJ {F}(u u1 u2:state 64 F)base oev ocont rec ev parent k:Yx3 u base oev ocont rec ev ->Ya u(strlit "rec")rec ->Ya u(strlit "parent")parent ->Yl u rec 0=panSem.Word parent ->Yl u rec 16=panSem.Word k ->k<>n2w 0 ->evaluate(Y7B,u)=(None,u1) ->evaluate(YZ2,u1)=(None,u2) ->exists prev m48 m56,Yx3 u2 base oev ocont prev parent/\w2n ev+280<=w2n prev/\ Yl u rec 48=panSem.Word m48/\Yl u rec 56=panSem.Word m56/\w2n m56<=w2n m48/\w2n m48<=w2n prev/\scratchStart<=w2n m56/\ memory u2=memory u.
Proof.
intros(Ev&Cc&Chain&O0&O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as<-;contradiction. }
rewrite Saved in P0;injection P0 as<-.
destruct(YcMU _ _ _ _ E1)as(v1&V1& ->);cbn[eval]in V1;unfold Ya in P;rewrite P in V1;injection V1 as<-.
destruct(YcMU _ _ _ _ E2)as(v2&V2& ->).
assert(Ru:Ya(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(Y0j _ _ _ _(Ybj _ _ _(n2w 8)Ru)V2)as(w& -> &Mw).
change(Yl u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as<-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(YdAD u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QJx.
Module Qad9.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QJ.
Lemma YdAK {F} fn args p(s t:state 64 F)out:evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qad9.
Module Qnk.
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
Import QT QN QU Qam QkO QbX QdS QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qhw Qaj Qa5u QQ QJ Qad9.
Definition YIJ(rec:word 64)(a:word 64):=exists off,off<104/\a=(rec+n2w off)%w.
  Definition YdAL {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u -> (forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma YdAM {F} root(start:state 64 F)ok:YdAL(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdAL R fs_ok)fields(s t:state 64 F)rec ret:R(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\ YaxP fields s entry rec/\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &L&Call&End).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(YdAK _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _<- _;apply bool_decide_spec;reflexivity));exists[];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(YbT s u _(Var Local key)_ w(YdQ _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybr _ _ _ _ Put)as(Lu&Gu).
destruct(IH u(Cl _ _ _ _ Path(seq_right_run _ _ _ _ Put)ltac:(intros;discriminate)ltac:(intros;discriminate)) (YI _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(entry&last&out&At&Code&Cur&Fields&Upper&Start&End).
+intros i k H;destruct(Keys i k(or_intror H))as(Rb&x&X);split;[exact Rb|exists x;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
*intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
*destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(YdI rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem YdAN {F} root(start:state 64 F)fields(s t:state 64 F)rec ret:reached root start(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\ YaxP fields s entry rec/\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof. exact(fill_resume_record_frame_R(reached root start)(YdAM root start fs_ok)fields s t rec ret). Qed.
Theorem YdAO {F} root(start s t:state 64 F)rec ret:reached root start YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall off,Ya s(strlit "out_start")off ->Yl entry rec 72=panSem.Word off) /\ (forall size,Ya s(strlit "out_size")size ->Yl entry rec 80=panSem.Word size) /\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YnP in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YaxO in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YII,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YII ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YII List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YII)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity. }
destruct(YdAN root start YII u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qnk.
Module QId.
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
Import Qhw Qaj QQ QJ Qnk.
  Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdAL R fs_ok)(s t:state 64 F)rec ret:R YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "child_mem_mark")m ->Yl entry rec 56=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 ->Yl entry rec k=Yl s rec k) /\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YnP in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YaxO in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YII,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YII ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YII List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YII)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate] |apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YII u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem YdAP {F} root(start s t:state 64 F)rec ret:reached root start YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "child_mem_mark")m ->Yl entry rec 56=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 ->Yl entry rec k=Yl s rec k) /\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(resume_record_marks_R(reached root start)(YdAM root start fs_ok)s t rec ret). Qed.
End QId.
Module QJM.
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
Import QT QN QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK Qma Qhw Qag QJ QEM Qap Qx4 QpM Qeh Qs9 Qs1 QIy Qqa QmR QwL QnH Qav.
Import alignment.
Import Parameters.
  Definition open_ready {F}(u:state 64 F)msg:=exists fp sp len gas bank,FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\ scratchStart<=w2n fp/\(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64/\ Yl u msg 120=panSem.Word len/\w2n len+63<dimword 64/\Yl u msg 40=panSem.Word gas/\Yl u msg 48=panSem.Word bank.
Example start_child_fragments:Y1w Yf5=true/\decls_good YpF Yf5=true/\excludes_site YFp neutral Yf5=true/\ check_live false Yf5=true/\ Y1w YnP=true/\decls_good YpF YnP=true/\excludes_site YFp neutral YnP=true/\ check_live false YnP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdAQ:YrL Yf5.
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdAR:YrL YnP.
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition YdAS(f:funname):bool:=neutral f&&negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qag.entry_ok(strlit "evm_empty")YdAS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")YdAS Yf5=true.
Proof. vm_compute;reflexivity. Qed.
End QJM.
Module QE6.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QJ QaA QjO Qcu Qag Qtb Quj.
Definition YdAT:=(match Yh guestFn_start_child with Dec _ _ _(Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip)end).
Definition start_setup(p:prog 64):=no_body_return p&&keeps_key(strlit "ev")YnL p&&keeps_key(strlit "cur_cont")YnL p&&Yhb(strlit "cm")p&&Yhb(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=YdAT in start_setup a=true/\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YX6 {F} (s:state 64 F)parent prev msg kind:=code s=Yi/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\Ya s(strlit "cm")msg/\Ya s(strlit "kind")kind.
Lemma YdAU {F} p q(s t:state 64 F)ret parent prev msg kind:start_setup p=true ->YX6 s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(p,s)=(None,u) /\YX6 u parent prev msg kind/\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros((((Flow&E) &R) &M) &K) (Cs&Ev&Rec&Msg&Kind)Run.
destruct(YdO p q s t ret(YbMk _ Flow)Run)as(u&Pre&Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold YX6,Ya;rewrite(evaluate_code_invariant _ _ _ _ Pre), (Yao _ _(proj1 active_writer_table)(p,s)Cs E _ _ Pre),(Yao _ _(proj2 active_writer_table)(p,s)Cs R _ _ Pre), (Yl4 _ _ M _ _ _ Pre I),(Yl4 _ _ K _ _ _ Pre I);auto.
Qed.
End QE6.
Module QMG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu Qhw.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import QMJ Qft.
Definition YdAV {F} f:=forall vs p ls rt,lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@YbNz F p.
Local Opaque Yi.
Lemma YdAW {F} allow f d: @YbO0 F allow ->FLOOKUP Yi f=Some(YbNx d,(Yh d,One)) ->check_quiet allow(Yh d)=true ->@YdAV F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(YbO1 _ Env _ Check).
Qed.
Local Transparent Yi.
Definition quiet_names names(f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma YdAX {F} names:(forall f,List.In f names ->@YdAV F f) ->@YbO0 F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k&In&Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition YdAY:=map strlit["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma YdAZ {F}:@YbO0 F(quiet_names YdAY).
Proof.
apply YdAX;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(YdAW(fun _=>false)_ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdAW(fun _=>false)_ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YdAW(fun _=>false)_ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma YdAa {F}:@YdAV F(strlit "frame_exception").
Proof. apply(YdAW _ _ guestFn_frame_exception YdAZ);vm_compute;reflexivity. Qed.
Lemma YdAb {F}:@YdAV F(strlit "frame_start").
Proof.
apply(YdAW(quiet_names[strlit "frame_exception"])_ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply YdAX;intros f[<-|[]];exact YdAa.
Qed.
Lemma YdAc {F}:@YbNz F YnP.
Proof.
apply(YbO1(quiet_names[strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply YdAX;intros f[<-|[<-|[]]];[exact YdAb|].
intros vs p ls rt L;exact(YdAZ(strlit "state_snapshot")_ _ _ _ eq_refl L).
Qed.
End QMG.
Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QcI Qaf QbI Qag Qav QEM QY Qaa QZ Qap Qx4 QpM Qeh Qrv Qs9 Qs1 Qvt QC9 QIy QEg QJx QU QEV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition YdAd {F} root(start:state 64 F):= (forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->Yd9v dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,low a ->misses_words a dst(flatten v)) /\ (forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem YdAe {F} root(start s t:state 64 F)p r base oev ocont rec ev:code start=Yi ->YqZ root=true ->reached root start p s ->Y1w p=true ->decls_good YpF p=true ->excludes_site mark_store neutral p=true ->Yth YpF s ->YNO s ->Yx3 s base oev ocont rec ev ->YdAd root start ->evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res&Resb)Run a La.
destruct neutral_frame_globals as(Gev&Gcc);apply Bool.andb_true_iff in Fn as(Kev&_).
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Placed as(Ev&_&Chain&_);destruct(YcMa s base rec ev(YdAB s base rec ev Chain))as(B&R).
destruct(Yuu ev R)as(_&Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in*;lia).
refine(YcMR p s a 0 Cs _(p,s)(reached_root _ _)(Y6i _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite(proj2(Yaf(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(Yd9v e value)eqn:G.
+destruct Em as(w&Gw&Sw).
assert(Es:YNO u).
{ destruct(Yd9r p s _ u _ _ Path Gw)as(x&Gx&Sx);exists x;split;[exact Gx|congruence]. }
exact(YdAH u e value rec ev dst v a(proj1(YcMy YpF guest_sizes_good p s _ u Cs Dg Gl Path))Es G Eu R B D V(or_introl Below)).
+pose proof(YaR mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(reached_trans _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(reached_trans _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.
Module QadA.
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
Import QT QU QaO QN Qbe Qvf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QcI Qr7 QJ Qbs QaCr Qa11 QaN QEr.
Theorem YdAf {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YOv addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply Y4k;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXF s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Ybf6.
+apply Y4k;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YcOk Ybf4].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YG3 _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybr _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Lemma YdAg {F} dst size addr full d p:zero_block d p ->Ya0Z(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) -> @YcOm F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x&Bound&Cur&D)E.
pose proof(Ya0a(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YC1 x size d);split;[apply Ya0Y,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(Ya7R _ _ _(YcOn d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(Y2T s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YdAf d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3e p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(YqD _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Ywl]in NI;rewrite word_add_n2w in NI.
pose proof(YqD _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Ywl]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(YqD _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Ywl]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Theorem YdAh {F}(s:state 64 F)dst size addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YfJ(Yh guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply Ybf5;intros q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y8L(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y8L in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y9H en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y9H st dst size ->YOv addr cmd st)by exact(Safe en C q t More)end.
apply(YcOr dst size addr).
2:{ apply YcOr;[|apply YcOr;[|intros st _;apply Y4k;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdAg dst size addr true 8)|apply(YdAg dst size addr false 1)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y8A guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YcOq,YcOp.
all:first[apply(YdAg dst size addr true 32)|apply(YdAg dst size addr true 8)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y8A guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End QadA.
Module Qvw.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Import QtK QJ Qaf QcI QEM Qap Qx4 QpM Qeh Qs9 Qvt QEg QJx Qaq.
Import Parameters.
Import alignment.
Import LowCells QcI.
Import list.
Import alist.
Open Scope N_scope.
  Section Family.
Context {F:Type}(W:funname->bool).
  Definition YdAi(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h|_=>True end.
Definition YdAj(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,W f=true/\YJ p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s) /\YdAi p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:= |av_root:reached_av root start root start|av_child p s q u:reached_av root start p s ->child_run p s q u ->~YdAj p s q u ->reached_av root start q u.
Definition YdAk root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,reached_av root start p s/\W f=true/\YJ p f args/\entry_call s f args q ls rt/\e=set_locals ls(dec_clock s).
Lemma Y9r root(start:state 64 F)p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
  Lemma YdAl root(start:state 64 F)p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~YJ p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f&a&_&_&_&H&_);exact(N f a H). Qed.
Lemma YdAm root(start:state 64 F)p s q u f a:reached_av root start p s ->child_run p s q u ->YJ p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&Wg&H&_).
destruct p;cbn[YJ]in Here,H;try contradiction;destruct Here as[->_];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma YdAn root(start:state 64 F)k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g&b&_&_&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Theorem YdAo root(start:state 64 F)q u:reached root start q u ->reached_av root start q u \/exists body e,YdAk root start body e/\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body&e&Call&In)].
+destruct(classic(YdAj p s q u))as[(f&args&ls&rt&Wf&Here&Entry& -> &_)|Not].
*right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
*left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
  Definition YdAp(low:word 64->Prop)root(start:state 64 F):= (forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->Yd9v dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,low a ->misses_words a dst(flatten v)) /\ (forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem YdAq low root(start:state 64 F):YdAp low root start -> (forall body e,YdAk root start body e ->forall a,low a ->YfJ body e a) ->YdAd low root start.
Proof.
intros(Av&Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(YdAo _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(YdAo _ _ _ _ R)as[A|(body&e&Call&In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
  Definition YdAr root(start:state 64 F):= (forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->Yd9v dst_e val_e=false ->mark_store(panLang.Store dst_e val_e)=false ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->forall a,YNa rec ev a ->misses_words a dst(flatten v)) /\ (forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YNa rec ev a ->a<>byte_align dst).
Theorem YdAs root(start:state 64 F):code start=Yi ->(forall f,W f=true ->neutral f=true) ->YdAr root start -> (forall p s f args q ls rt,reached_av root start p s ->W f=true ->YJ p f args ->entry_call s f args q ls rt ->forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->YNa rec ev a ->YfJ q(set_locals ls(dec_clock s))a) ->YdAG root start.
Proof.
intros C0 Nw(Av&Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(YdAo _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)]; [exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(YN _ _ C0 _ _(Y9r _ _ _ _ Ap))as Cs.
destruct(YcMn s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(YdAo _ _ _ _ R)as[A|(body&e& (p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->) &In)]; [exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(YN _ _ C0 _ _(Y9r _ _ _ _ Ap))as Cs.
destruct(YcMn s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge&Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.
  Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma YdAt root(start:state 64 F)p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.
  Lemma YdAu root(start:state 64 F)p s:YdAr W root start ->reached_av W root start p s ->YdAr W p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(YdAt _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(YdAt _ _ _ _ _ _ Rp R)).
Qed.
Lemma YdAv low root(start:state 64 F)p s:YdAp W low root start ->reached_av W root start p s ->YdAp W low p s.
Proof.
intros(Av&Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(YdAt _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(YdAt _ _ _ _ _ _ Rp R)).
Qed.
End Transfer.
End Qvw.
Module Qmp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaj QbK Qbk Qaq Qac Qaf Qak Qfx Qgu Qdx Qd0 Qf0 Qbf Qvw.
  Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader Yi guestAst evaluate.
Section YdAw.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u.
Lemma Y3B(x y:state 64 F):Yx y=Yx x ->Lift x ->Lift y.
Proof. intros E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma YdAx(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma YdAy:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma YdAz n site f args:YFY(effect_function boundary n)f=true ->YJ site f args ->YcR root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Y3B x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply YdAx;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(Yqm root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma YdB0 n p:Yeo(effect_function boundary n)p=true ->Yez root start Lift p.
Proof using Type*.
intro Check;refine(YAr root start Lift Y3B _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Y3B x t);[exact(YdJ _(Yb3 5)q Pass x t r(YN _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(YdAz n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=Yeo(effect_function boundary n)q=true \/RO q=true.
Lemma YdB1 kind f args(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt -> (match kind with Some(_,Some _)=>False|_=>True end) ->YdAj(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma YdB2 key sh f args q(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->YdAj(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma YdB3 p(s:state 64 F)q u:RO p=true ->child_run p s q u ->~YdAj(eff_B boundary)p s q u ->code s=Yi ->Lift s ->RO q=true/\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in*;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(Y3B _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(Y3B s u);[exact(YdJ _(Yb3 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[]k]|][h|]]|];cbn[arithmetic_read_only]in Ro; (lazymatch type of Ro with false=true=>discriminate Ro|_=>idtac end); (apply(YdB1 _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(Y3B _ _ eq_refl L)]|].
exfalso;apply NE;apply(YdB2 key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(Y3B _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(Y3B s u);[|exact L].
exact(YdJ _(Yb3 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[]k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs&A&Look&_);rewrite C in Look.
apply(Y3B s _);[|exact L].
exact(Yb3 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YdB4 n p(s:state 64 F)q u:Yeo(effect_function boundary n)p=true ->RO p=false ->child_run p s q u -> ~YdAj(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold Yeo in Ck;unfold RO in Ro;destruct Edge;cbn[Yfm]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(Y3B _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(YdB0 n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck|_=>idtac end);apply andb_true_iff in Ck as(_&Wo).
unfold YFY in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdB1(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdB1(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(Y3B _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(Y3B _ _ eq_refl L)]|].
destruct Ck as(Wo&_);unfold YFY in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdB2 key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdB2 key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(Y3B _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(Y3B _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfU p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(YdB0 n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(Y3B _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(Y3B u _ eq_refl(YdAz n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem YdAw q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x/\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(YdAy Ps)|exact Ck0].
- destruct IH as(L&n&Ck).
pose proof(Y9r _ _ _ _ _ R)as At;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+destruct(YdB3 p s q u Ro Edge NE C L)as(Rq&Lu);split;[exact Lu|exists n;right;exact Rq].
+destruct Ck as[Ck|Ck];[|congruence].
destruct(YdB4 n p s q u Ck Ro Edge NE At L)as(Cq&Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y9r _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YdAx;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(YdAw q x Ck0 Ps R))].
Qed.
End YdAw.
End Qmp.
Module PlacedSites.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ Qap Qaa QZ QaG Qmn QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO QaD Qdw Qby QQ Qag ProtectedGlobal QcI Qae Qad QY.
Import Qdu Qh6 Qam Qfh Qmy Qnw QnV QdT QZ Qaa Qka Qfx Qgu Qak QbK Qaq Qbk Qba QaV Qac Qir QfR Qaf Qfa Qnh QgH QbQ QaF Qpu Qay Qao Qbo Qaj Qm7 Qob Qes QlK Qbf Qmp Qvw.
Local Opaque Yi guestAst evaluate dispatcher arithmetic_reader.
  Definition placed_at {F}(ev:word 64)(x:state 64 F):=YF x ev/\Yhs x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
End PlacedSites.
End PlacedSites.
Module Qqk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbQ QZ Qxf Qc8 Qar Qes.
Lemma YV4 {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:mapped s ->empty_word s ->YF s parent ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YZ t ->exists child rec,ret=ValWord child/\YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Yhs t child/\Yl t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run(hp&fp&top& (Hp&Fp&Top) &_&_&Floor&Order&_).
destruct(YbVf s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)as(child&rec&base& -> &Ev&Cur&Arena&Below&Bank&_&Ptr&Height&Cap).
destruct Arena as(f' &sp' &Fp' &Sp' &Left&Right).
rewrite Fp in Fp';injection Fp' as<-;rewrite Top in Sp';injection Sp' as<-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32/\0<32<=1024/\scratchStart<=w2n base/\w2n base+32*32<=w2n child/\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp/\w2n fp<=w2n top/\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End Qqk.
Module QFX.
Import QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh Qch QbQ Qby Qag QaG Qes Qa7.
Lemma YYP {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Yhs s ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\empty_word t/\Yhs t ev.
Proof.
intros M Empty Ev Fr Cur Gap(base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Hi&Lo&Low&Ordered&Top)Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(Yao k helpers _(YnY,s)(proj1 M)_ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->YczN t ev rec(ev+n2w i)%w(Yl s ev i)).
{ intros i In;apply(YczP s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply YdI in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8(or_introl eq_refl))as(Et&Ct&Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w&Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold Yl;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QFX.
Module Qct.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ QbQ Qaa QC2 QA9 QgH Qaj Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import Qes QfP QFX QaG.
Definition Ya9 {F}(s:state 64 F)ev rec:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s/\Yhs s ev.
Lemma YiU {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Ya9 s ev rec ->Ya9 t ev rec.
Proof.
intros E(V&C&B&P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|exact(Yd9E s t ev E P)]]].
Qed.
Theorem YdB5 {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->YkC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ya9 t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&_).
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Ya9 before ev rec).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- exact(YiU s before ev rec(eq_trans Eq(Yd8x s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))Live).
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8x s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
destruct(YiU s st ev rec(eq_trans(f_equal(@Yx F)Hst)Same)Live)as(V&R&B&P).
exact(YiU u before ev rec(f_equal(@Yx F)Res) (YYP st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(YiU last t ev rec End);destruct Pre as(V&R&B&base&sp&cap&fp&top&Ptr&Sp&Cap&Rest).
destruct(YLE _ _ _ _ R Tail)as(Gl&Keep).
assert(W:forall i,i<=232 ->Yl last ev i=Yl before ev i).
{ intros i Small;unfold Yl;destruct Keep as[Eq|(_&Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qct.
Module QcF.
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
Import QT QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 QaZ Qap Qbe QgI QeE QdQ Qab.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX.
Definition YQU {F}(s:state 64 F)tab off:word 64:=theWord(Yl s tab off).
Definition YEc {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(YQU s tab 0))(w2n(YQU s tab 8)/8) (Build_table_arrays(YQU s tab 32)(YQU s tab 40)(YQU s tab 48)(w2n(YQU s tab 80)/2)).
Lemma YrX {F}(s:state 64 F)hp r:Ybl s hp r ->YEc s(Yo r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&pos&next&live&slots&Lay&Head&_).
change(YdN s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
change(Ydd s tab(YrD slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YEc,YQU;cbn[Yo];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Yba {F}(s:state 64 F)hp stop a b:Ybl s hp a ->Ybl s stop b ->Yo a=Yo b ->a=b.
Proof. intros A B Same;rewrite<-(YrX s hp a A),<-(YrX s stop b B);now rewrite Same. Qed.
End QcF.
Module QadB.
Import alignment.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9 Qbv Qsd QcU Qbi QaD QaJ.
Definition YdB6 {F}(s:state 64 F)hp msg(other:list table_instance):=exists account storage,List.Forall2(YaU s msg)message_access_rows[account;storage] /\ YEv s account/\YEv s storage/\ exists owns,Ydn s hp owns(other++[account;storage]) /\ List.NoDup(map Yo(other++[account;storage])).
Lemma YdB7 {F}(s:state 64 F)hp msg child other:YdB6 s hp msg other ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->exists account storage,Yo account=load_table(memory s)child 168/\Yo storage=load_table(memory s)child 176/\ Yaw account=20/\Yaw storage=52/\YaT s hp account/\YaT s hp storage/\ Yau(YV storage)account.
Proof.
intros(a&b&Rows&A&B&owns& (Items&Apart) &Unique)Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da&Sa) &Wa&_),RB as((Db&Sb) &Wb&_).
change(Yl s msg 152=Word(Yo a))in Sa.
change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:Yo a<>Yo b).
{ rewrite map_app in Unique;change(List.NoDup(map Yo other++[Yo a;Yo b]))in Unique.
apply(List.NoDup_remove_2(map Yo other)[Yo b](Yo a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold load_table,Yl in*;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End QadB.
Module QjU.
Import alignment.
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
Import QU QhI QbY Qab Qat QfS Qa9 Qbv QcU QaJ Q3R QEl Qbh.
Definition YdB8(child:word 64)(b:word 64)(n:N):=b=child/\n=280.
Definition YfF {F}(s:state 64 F)hp child account storage:=Yo account=load_table(memory s)child 168/\Yo storage=load_table(memory s)child 176/\ Yaw account=20/\Yaw storage=52/\YaT s hp account/\YaT s hp storage/\ Yau(YV storage)account/\Yau(YdB8 child)account/\Yau(YdB8 child)storage.
Lemma YdB9 {F}(s:state 64 F)floor r child:Ybl s floor r ->w2n floor<=w2n child ->Yau(YdB8 child)r.
Proof.
intros(Base&Width&Wide&Contents)Low b len c n[-> ->]Seg;right.
destruct(YcE s floor _ _ _ _ Contents Base Wide c n Seg)as(_&_&End);lia.
Qed.
Lemma YdBA {F}(start:state 64 F): (forall s child,reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->Ya s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64/\YfF s hp child a b) ->Yd6H start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp&a&b&Room&Pa&Pb&Wa&Wb&Ra&Rb&Sep&ChildA&ChildB).
exists hp,a,b;exact(conj(proj1(Yd62 a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End QjU.
Module Qs2.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QYY Qau Qho Qabw.
Theorem Ylk {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoY base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&pos&frontier&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
destruct Shape as[(_&Empty&_)|(Pos&root&tag&Routed)].
- exact(Yd5k s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,Yde;lia).
assert(Rdy:Yxu s tab(array_keys a)(array_nodes a)(array_order a)size(Qat.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YbmY s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Len Top Apart Run cell Own).
+refine(Yd5u s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qs2.
Module QadC.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QcU Qbh Qbv.
Import Qs2 QDU QjU Qfu.
Theorem YdBB {F}(s t:state 64 F)hp child account storage target key value ret:YfF s hp child account storage ->YH child ->Ybl s hp target ->Yau(YV account)target ->Yau(YV storage)target ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfF t hp child account storage.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(Ylk s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(YOh s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,YaT s hp r ->Yau(YV r)target ->YaT t hp r).
{ intros r R Sep;apply(Yfc s t hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Contents) &_).
intros b n x Seg Own;destruct(YcE s hp _ _ _ _ Contents Base Wide b n Seg)as(Low&Len&Top).
exact(W b n x Low Len Top(proj1(YfV _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;destruct Fr as(Low&End&_);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YfF;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End QadC.
Module QBp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QaJ Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qap QcF QjU Qbv.
Lemma YGI {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\YfF s hp child a b.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Yba s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Yba s floor hp b storage(proj1 Rb)Bready Pb)).
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold YfF;rewrite Ac,St;unfold load_table;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite<-Aeq in Aready;rewrite<-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End QBp.
Module Qr0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaD Qby ProtectedGlobal.
Import QbQ Qes.
Local Opaque Yi guestAst evaluate dispatcher.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s/\Yhs s ev/\Ydg s bs pl rows n bo arr tx log builder msg fence first.
End Qr0.
Module QNa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qkd Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdBC {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s ->Result s -> (forall x y j,reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->Live x ->Result y/\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(Yaz YA driver s)as(k&W).
destruct(Yai4 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->reached driver s Yce u ->Result u ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros At Before More;[exact Before|].
destruct(Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(Yaxn s));[exact(Rf s(Ydf s)eq_refl R0)|intros _;exact(Lf s(Ydf s)eq_refl L0)].
Qed.
End QNa.
Module QNU.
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
Import QT QN QU Qax QkO QaA QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qa2 Qa2i QaA8 QaA7 QxR Qbe QNm Qex Qad QmC QpL QNX QaFe QaAT Qbf.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Lemma YdBD {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->evaluate(YSY,s)=(Some(panSem.Return ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YPK).
pose proof(Yawq s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMW _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(Yd8 entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdBE {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y7O,s)=(Some(panSem.Return ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\Yeh s x(w2n dst)(w2n n) /\ evaluate(YUk,x)=(Some(panSem.Return ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y7O with Seq ?p ?q=>destruct(YdO p q s t ret(fun a b w R=>YnG p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVv s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YdO p q entry z ret(fun a b w R=>YnG p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVx entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdBF {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->evaluate(YSY,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(YbuV _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YPK).
pose proof(Yawq s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMW _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(YbuV _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(Yd8 entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdBG {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y7O,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\Yeh s x(w2n dst)(w2n n) /\ evaluate(YUk,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y7O with Seq ?p ?q=>destruct(YbuW(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVv s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbuV _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YbuW(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVx entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QNU.
Module QPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qfx Qgu Qfa.
Local Opaque Yi guestAst evaluate dispatcher.
Import QpL.
Example immediate_tail_checked:Yeo(effect_function YcN 2)YUk=true.
Proof. vm_compute;reflexivity. Qed.
End QPk.
Module QadD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Definition YdBH key:exp 64:=Op Add[Var Local(strlit "stk");Panop Mul[Op Sub[Op Sub[Var Local(strlit "sp");panLang.Const(n2w 1)];Var Local key];panLang.Const(n2w 32)]].
Definition YdBI(base sp index:word 64):=(base+n2w(32*(w2n sp-1-w2n index)))%w.
Lemma YdBJ {F}(s:state 64 F)key base sp index:Ya s(strlit "stk")base ->Ya s(strlit "sp")sp ->Ya s key index ->w2n index<w2n sp ->eval s(YdBH key)=Some(ValWord(YdBI base sp index)).
Proof.
intros B H I Range;cbn[YdBH eval extra.OPT_MMAP];rewrite B,H,I;cbn.
assert(U:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
assert(V:w2n(sp-n2w 1-index)%w=w2n sp-1-w2n index)by(rewrite word_sub_w2n;[now rewrite U|rewrite word_ls_w2n;apply N.leb_le;lia]).
rewrite(proj1 WORD_ADD_0).
change(Some(ValWord(base+(sp-n2w 1-index)*n2w 32)%w)=Some(ValWord(YdBI base sp index))).
unfold YdBI;replace(32*(w2n sp-1-w2n index))with(w2n(sp-n2w 1-index)%w*32)by lia.
rewrite<-word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Lemma YdBK(base sp index cap ev:word 64):w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n index<w2n sp ->w2n base<=w2n(YdBI base sp index) /\w2n(YdBI base sp index)+32<=w2n ev.
Proof.
intros Fit Size I;unfold YdBI;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QadD.
Module QL0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qfx Qgu Qfa.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNm Qbe Qa7.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVn n)].
Lemma push_charge_checked n:Yeo(effect_function YcN 1)(push_charge n)=true.
Proof. reflexivity. Qed.
End QL0.
Module QadE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qam.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QL0.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ybc(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
End QadE.
Module QUv.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj Qab Qa2 Qa2i QaA8 QaA7 QxR Qbe Q1t.
Definition YdBL(b:N):exp 64:=Op Sub[Var Local(strlit "op");Const(n2w 143)].
Definition YdBM b:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "op_swap")[YdBL b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=match Ygr(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YdBN:=List.map N.of_nat(List.seq 144 16).
Example reflected_swap_routes:List.map routed_leaf YdBN=List.map(fun b=>Some(YdBM b))YdBN.
Proof. vm_compute;reflexivity. Qed.
Lemma YdBO b:144<=b<=159 ->routed_leaf b=Some(YdBM b).
Proof.
intros Range;apply(YbuE _ _ _ _ reflected_swap_routes).
unfold YdBN;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YdBP {F} (s:state 64 F)b:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->eval s(YdBL b)=Some(ValWord(n2w(b-143))).
Proof.
intros Range O;unfold YdBL;cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 143)%w)=Some(ValWord(n2w(b-143)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 143:word 64)%w)YdBN=List.map(fun i:N=>w2n(n2w(i-143):word 64))YdBN)by(vm_compute;reflexivity).
assert(In:List.In b YdBN)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YbuE _ _ _ _ Table In).
Qed.
Definition YdBQ(n:word 64):=FEMPTY|+ (strlit "item",ValWord n).
Lemma YdBR n:lookup_code Yi(strlit "op_swap")[ValWord n]=Some(Yh guestFn_op_swap,(YdBQ n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_swap")=Some([(strlit "item",One)],(Yh guestFn_op_swap,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YdBS {F} b(s t:state 64 F)rv:144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(YdBM b,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(Yh guestFn_op_swap,set_locals(YdBQ(n2w(b-143)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold YdBM in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdBP s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdBR in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Lemma YdBT {F} b(s t:state 64 F)rv:144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(YdBM b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->exists u,evaluate(Yh guestFn_op_swap,set_locals(YdBQ(n2w(b-143)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold YdBM in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YdBP s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YdBR in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
End QUv.
Module QDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qfx Qfa.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YdBU(b:N):= ((95<=?b) && (b<=?127)) ||Yyl YcN 3(n2w b).
End QDb.
Module QadF.
Import QaH Qaa.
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
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QaB QcA QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qib Qck Qap QcA.
Lemma YdBV {F}(post u:state 64 F)rec:code post=Yi ->globals u=globals post ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=dimword 64 ->caller_path(Ylo "frame_start")Ycj u prepared post ->forall a,w2n a<scratchStart ->memory u a=memory post a.
Proof.
intros C G Cur Low Fit Path a Small;rewrite G in Cur.
destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY post last rec C Cur Snap)as(_&Keep);injection Same as Mt _.
rewrite<-Mt;apply Keep;intro E;subst a;rewrite Yq in Small by lia;lia.
Qed.
End QadF.
Module Qb2.
Import QR2 Qaa.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qdw QW5 QR2 Qau Qap Qbv.
Definition Ybi {F}(s:state 64 F)child msg:=load_table(memory s)child 168=load_table(memory s)msg 152/\load_table(memory s)child 176=load_table(memory s)msg 160.
Lemma YoC {F}(s t:state 64 F)child msg:memory t=memory s ->Ybi s child msg ->Ybi t child msg.
Proof. unfold Ybi;now intros ->. Qed.
Lemma YdBW {F}(s t:state 64 F)bs tx msg fence first owns child:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child -> (forall addr,YJQ owns addr ->memory t addr=memory s addr) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros G Region Fr Keep(Ac&St).
pose proof G as(hp&old&fresh&warm&_&_&_&_&_&_&MsgEnd&First&_).
destruct Fr as(Scratch&End&_);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Keep;right;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Keep;assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)). }
unfold Ybi;rewrite !C,!M by lia;auto.
Qed.
End Qb2.
Module QaR.
Import Qbm.
Import alignment.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa0 Qa9 Qb3 Qbi QaD QaJ Qdw.
Definition Y7 {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=exists hp old fresh warm,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\ Ydn s hp owns((old++fresh)++warm) /\List.NoDup(map Yo((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma Yzj {F}(s:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Group&Unique&Bounds).
exists h,os,fs,ws;exact(conj H(conj A(conj Max(conj Bs(conj Tx(conj Fence(conj Msg(conj Top(conj B(conj T(conj O(conj R(conj W(conj(Y8M s h owns _ Group)(conj Unique Bounds))))))))))))))).
Qed.
Lemma YpV {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet stop:let base:=YS bs pl rows n bo arr tx log builder fence first in Y7 s bs tx msg fence first(Yai base packet stop) ->Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros base(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W& (Members&Apart) &Unique&Bounds).
exists h,os,fs,ws;split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact Top|]]]]]]]].
split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact W|]]]]].
split;[split;[|exact Apart]|split;[exact Unique|intros b len Own;apply Bounds;now left]].
intros r In;destruct(Members r In)as(Ready&Places);split;[exact Ready|].
intros b len d size Own Reg;exact(Places b len d size(or_introl Own)Reg).
Qed.
End QaR.
Module QadG.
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
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa9.
Import alignment.
Import QbE.
Import Qhl ProtectedGlobal.
Import Qap QcF QjU QadC Qbv QaR.
Theorem YdBX {F}(s t:state 64 F)bs tx msg fence first owns child hp a b o row tab key value ret:Y7 s bs tx msg fence first owns ->Yn s hp ->YfF s hp child a b ->YH child ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->o<>warm_fields ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfF t hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Fr Ac St Other Member Slot M T K V Run.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Sel:exists r,List.In r(old++fresh) /\YaU s(owner_record o bs tx msg)row r).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |contradiction].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;left;apply in_elt|exact Bind].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&r&post& -> &Bind);exists r;split;[apply in_or_app;right;apply in_elt|exact Bind]. }
destruct Sel as(r&Ir& ((_&Tab) &_));rewrite Slot in Tab;injection Tab as ->.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Aeq:a=account)by(exact(Yba s hp hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Yba s hp hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yo r<>Yo q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yo(old++fresh))[Yo storage](Yo account)Unique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yo(old++fresh)++[Yo account;Yo storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yo(old++fresh))[Yo storage](Yo account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yo(old++fresh))[](Yo storage)TailUnique).
apply in_or_app;left;rewrite<-Eq;apply in_map;exact Ir. }
refine(YdBB s t hp child a b r key value ret C Fr(proj1(proj1 Group r R))_ _ Ptr Limit M T K V Run).
- rewrite Aeq;exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
- rewrite Beq;exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
Qed.
End QadG.
Module QadH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QaD.
Import QaJ Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qap QjU Qbv QadG.
Theorem YdBY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b o row tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YfF s hp child a b ->YH child ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->o<>warm_fields ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfF t hp child a b.
Proof.
exact(YdBX s t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child hp a b o row tab key value ret).
Qed.
End QadH.
Module QadI.
Import alignment.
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
Import QaX.
Import SourceSemantics.
Import QaT QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9 Qsd QcU Qbi QadB Qbh.
Lemma YdBZ {F}(s t:state 64 F)hp msg other:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YdB6 s hp msg other ->YdB6 t hp msg other.
Proof.
intros Mem Dom Byte(a&b&Rows&A&B&owns&G&ND).
assert(Items:forall q,List.In q(other++[a;b]) ->YEv s q ->YEv t q).
{ intros q I Q;exact(proj2(Yh6 s t hp q Mem Dom Byte(conj(proj1(proj1 G q I))Q))). }
exists a,b;split.
- inversion Rows as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rb End];subst.
constructor;[|constructor;[|constructor]];unfold YaU,Yan,Yl in*;rewrite Mem,Dom;assumption.
- split;[apply Items;[apply in_or_app;right;cbn;auto|exact A]|split;[apply Items;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[apply(YlZ s t hp hp owns _ G(N.le_refl _)Dom Byte);intros;now rewrite Mem|exact ND].
Qed.
Lemma YdBa {F}(s t:state 64 F)hp msg other:Yj t=Yj s ->YdB6 s hp msg other ->YdB6 t hp msg other.
Proof. intro Fr;exact(YdBZ s t hp msg other(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)). Qed.
End QadI.
Module QCk.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qr7 Qbe.
Import QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qhl Qa9.
End QCk.
Module QadJ.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qad QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU.
Lemma YdBb {F}(s:state 64 F)hp r:YaT s hp r ->YaT s Yy r.
Proof.
intros((Base&Width&Wide&Min&Ak&An&Ao&End&Rest) &Link).
pose proof Rest as(pos&next&live&slots&Layout&_);pose proof Layout as((_&_&Hi) &_).
exact(conj(conj Base(conj Width(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj Hi Rest))))))))Link).
Qed.
End QadJ.
Module Qxy.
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
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP QdQ.
Import alignment.
Import Qhg.
Local Opaque Yi guestAst evaluate.
Import Qf0 QpN QcH QhM QHF Q6C.
Definition YdBc tab ord cap(key hp:word 64)size:=w2n key+size+7<=w2n(tab:word 64) \/ (YbZq ord cap key/\ aligned 3 key/\ w2n key+size<=w2n hp).
Lemma YdBd {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->YdBc tab ord cap key hp size ->YBZ tab ord cap key size/\YpU tab hp ks ns ord cap stride key size.
Proof.
intros Lay Room Ah[Below|(After&Align&End)];pose proof Lay as((H&N&O) &K&KN&_).
- split;[right;lia|split;[apply Yblr;lia|split;[lia|apply(Yblt s tab ks ns ord pos size stride cap key Lay);[apply Yblr;lia|lia]]]].
- split;[left;exact After|];unfold YbZq in After.
apply aligned_iff in Align,Ah;change(w2n key mod 8=0)in Align;change(w2n hp mod 8=0)in Ah.
assert(Cells:forall a,YcI key size a ->w2n key<=w2n a/\w2n a+8<=w2n hp).
{ intros a(j&J& ->);rewrite(YoW key size j ltac:(pose proof(w2n_lt hp);lia)J);lia. }
split;[intros a Read;destruct(Cells a Read);split;[assumption|right;lia]|split;[lia|split;[right;lia|]]].
intros a Read;destruct(Cells a Read);unfold Yxq;repeat split;right;lia.
Qed.
End Qxy.
Module QadK.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QEe QcU QIc QuP Q2u Q1P Qxy.
Theorem YdBe {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBc tab(array_order a)(Yde a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdBd s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(Yde a)key size(Qat.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4u s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yde a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(Yd4x s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5X s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End QadK.
Module QadL.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QcU Qhg Qabm QYY Qau Qho Q2S Q9T.
Theorem YdBf {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in let cap:=Yde a in YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->YBZ tab(array_order a)cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,(w2n Yy<=w2n cell \/ (88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp)) ->YoY base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit Sep KeyFit M T K V Run base bytes cell Where Apart Own.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd5k s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd4v s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YuK in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,Yde;lia).
assert(Rdy:Yxu s tab(array_keys a)(array_nodes a)(array_order a)size(Qat.table_stride r)cap pos frontier)by(split;[exact Fresh|exists rt,l,g;auto]).
destruct Where as[High|(Base&Len&Top)].
*exact(YcQM s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier(Word value)key ret Rdy(proj1 Nx)ltac:(lia)ltac:(lia)MinCap Heap Floor Limit M T V K Width Run cell High).
*assert(Bounds:0<w2n frontier/\w2n frontier<=cap+1/\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YbmY s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))Base Len Top Apart Run cell Own).
+exact(Yd5f s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row Sep KeyFit M T V K Width Run base bytes cell Apart Own).
Qed.
End QadL.
Module QadM.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU Qau QuP Qfu Qac0 Qbv QlN QjU QadJ Qxy QadK QadL Qbh.
Theorem YdBg {F}(s t:state 64 F)hp r peer child key value ret:YaT s hp r ->YaT s hp peer ->Yau(YV peer)r ->YH child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBc(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall off,off+8<=280 ->load_table(memory t)child off=load_table(memory s)child off) /\ exists stop target,w2n hp<=w2n stop/\Yo target=Yo r/\Yaw target=Yaw r/\ YaT t stop target/\YaT t stop peer/\Yau(YV peer)target/\ Yau(fun b n=>b=child/\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base&Width0&Wide&Min&Ak&An&Ao&End0&pos0&z&ls&slots0&Lay0&_) &_).
destruct(YdBd s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Relative)as(Sep0&_&KeyRoom&_).
pose proof(YdBf s t hp r key value ret R Ptr Limit Sep0 ltac:(pose proof(w2n_lt hp);lia)M T K V Run)as W.
pose proof P as((PB&PW&PS&PC) &_).
assert(Pt:YaT t hp peer).
{ apply(Yfc s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcE s hp _ _ _ _ PC PB PS b len Seg)as(Low&Len&Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(YfV _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low&Hi&_);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold load_table;f_equal;apply(W child 280 _).
+left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(proj1(YfV _ _)(YdB9 s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YdBe s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns&ord&stop&H&Align&New)].
+pose proof(YdB9 t Yy r child(proj1(YdBb t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_&_&_&Min2&Ak2&An2&Ao2&End&pos&next&live&slots&Layout&_).
pose proof Layout as((_&NR&_) &_&KN&_).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(YdB9 t Yy q child(proj1(YdBb t stop q New))(proj1 Fr))as Child.
pose proof(Yd5z s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(YrR t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End QadM.
Module QadN.
Import alignment.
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
Import QQ Qhy QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI QbY Qab Qat QfS Qa9 Qbv Qae QlN QjU Qap QadM Qxy Q6C.
Theorem YdBh {F}(s t:state 64 F)floor hp child a b key value ret:YfF s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->mapped s ->Ya s(strlit "t")(load_table(memory s)child 168) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,w2n hp<=w2n stop/\YfF t stop child target b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Fr KeyLow AlKey Ptr Al Lim Fit M T K V Run.
rewrite<-Pa in T.
assert(Rel:YdBc(Yo a)(array_order(table_arrays_at a))(Yde(table_arrays_at a))key hp(Yaw a)).
{ right;split;[pose proof Ra as((_&_&_&_&_&_&_&End&_) &_);unfold YbZq;lia|rewrite Wa;auto]. }
apply(YrR s floor hp a ltac:(lia))in Ra.
apply(YrR s floor hp b ltac:(lia))in Rb.
destruct(YdBg s t hp a b child key value ret Ra Rb Apart Fr Ptr Al Lim Rel M T K V Run)as(Keep&stop&target&Grow&Adr&Width&Updated&Peer&Sep&Child).
exists stop,target;split;[exact Grow|unfold YfF;rewrite(Keep 168 ltac:(lia)),(Keep 176 ltac:(lia)),Adr,Width].
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Updated(conj Peer(conj Sep(conj Child Cb)))))))).
Qed.
End QadN.
Module Qx5.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qc9.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbj Qad Qae Qr7 Qbe QaL.
Import Q0d QaT QaB Qjf Qc9 QCk QjU QadN QcU Qbv.
Lemma Yi5 {F}(s t:state 64 F)hp child a b:Yj t=Yj s ->YfF s hp child a b ->YfF t hp child a b.
Proof.
intros Fr(A&B&Wa&Wb&Ra&Rb&Apart&Ca&Cb);pose proof(f_equal(@memory 64 F)Fr:memory t=memory s)as Mem.
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s t hp a Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Ra)(conj(Yh6 s t hp b Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem YdBi {F}(s t:state 64 F)child tab key floor hp a b ret:mapped s ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->YfF s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop target,w2n hp<=w2n stop/\YfF t stop child target b.
Proof.
intros M K Ev(D&Slot)Rows Fr Low Ak Hp Ah Lim Fit Run.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;rewrite K in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Addr:load_table(memory en)child 168=tab)by(change(load_table(memory s)child 168=tab);unfold load_table;unfold Yl in Slot;rewrite Slot;reflexivity).
destruct(YdBh en fin floor hp child a b key(n2w 1)rv(Yi5 s en _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit M ltac:(rewrite Addr;reflexivity)eq_refl eq_refl SetCall)as(stop&target&Span&Post).
assert(Out:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
exists stop,target;exact(conj Span(Yi5 fin t _ _ _ _ Out Post)).
Qed.
Theorem YdBj {F}(s t:state 64 F)child tab key floor hp a b:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->YfF s floor child a b ->YH child ->w2n floor<=w2n key ->aligned 3 key ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(delegated_warm,s)=(None,t) ->locals t=locals s/\exists stop target,w2n hp<=w2n stop/\YfF t stop child target b.
Proof.
intros M K Ev Slot Rows Fr Low Ak Hp Ah Lim Fit Run.
destruct(Ydh s t None _ _ Run)as(fn&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdBi entry z child tab key floor hp a b ret M eq_refl Ev Slot(Yi5 s entry _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit Call)as(stop&target&Span&Post).
split;[exact Names|exists stop,target;exact(conj Span(Yi5 z t _ _ _ _ Outer Post))].
Qed.
End Qx5.
Module QgY.
Import Qrz.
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
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa0 Qa9.
Import alignment.
Import QeO Qhl QbE QadH Qbh QjU QaJ Qx5 Qbv Qap.
Lemma Ycu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yj t=Yj s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E G;pose proof G as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Gl:globals t=globals s)by(exact(f_equal(@globals 64 F)E)).
refine(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp G H _ Al(conj(N.le_refl _)Lim)_ _ _ _ _);try now rewrite Gl.
- unfold Yn;now rewrite Gl.
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Lemma YdBk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b row key name:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YH child ->YfF s hp child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->List.In row tx_rows ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YfF t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Member Key Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(YdBY en fin bs pl rows n bo arr tx log builder msg fence first child hp a b transaction_fields row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yi5 s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yi5 fin t _ _ _ _ Exit New).
Qed.
Lemma YdBl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b addr ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YH child ->YfF s hp child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfF t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Addr Run;pose proof G as(h&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en(owner_record block_fields bs tx msg)(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(YdBY en fin bs pl rows n bo arr tx log builder msg fence first child hp a b block_fields row _ addr(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yi5 s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yi5 fin t _ _ _ _ Exit New).
Qed.
End QgY.
Module QadO.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QhW Qh9 Qc7 QmA.
Import alignment.
Import QhW Qh9 Qacc Qln Qig QjU Qfu Qbv Qbh QcU Qap.
Theorem YdBm input ctxt s0 k sys dispatch en last lower bs child hp a b rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yn en hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->YH child -> (forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->YfF en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YfF last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Order(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yo r) ->YaT en hp r ->YaT last hp r).
{ intros r Low R;apply(Yfc en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(YcE en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YkW en last addr rv(YN _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(YcE en hp _ _ _ _ Rep Base Wide(Yo a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(Yd7g input ctxt s0 k dispatch en last rv nib _ D(reached_trans _ _ _ _ _ _ Sys Active)Site High(Order _ Fld)Nib);[change(w2n hp<=scratchStart)in Limit;lia|exact Run]. }
unfold YfF;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QadO.
Module QadP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QaD Qdw.
Import QaJ Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Lemma YdBn {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:YaV s bs tx msg fence first owns -> (forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsF&TxF&Fence&Top&First&Bs&Ts&Block&Tx&Warm& (Items&Apart) &Unique&Bounds)Cover.
apply YcyG;exists hp,old,fresh,warm.
split;[exact H|split;[exact Al|split;[exact Limit|split;[exact BsF|split;[exact TxF|split;[exact Fence|split;[exact Top|split;[exact First|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[split;[|exact Apart]|]]]]]].
- intros r I;destruct(Items r I)as(R&Sep);split;[exact R|intros b len c k O Seg;exact(Sep _ _ _ _(Cover _ _ O)Seg)].
- split;[exact Unique|intros b len O;apply Bounds;now apply Cover].
Qed.
End QadP.
Module QadQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QaD.
Import QaJ Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qap QcF QjU Qbv.
Lemma YdBo {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->Yau owns a/\Yau owns b.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Yba s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Yba s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;exact(conj(proj2(proj1 Group account Ia))(proj2(proj1 Group storage Ib))).
Qed.
End QadQ.
Module QoB.
Import QaD Qaa.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qap Qbv Qbe QaJ Qau QadQ QjU QcU Qfu Qb2 Qbh Qa9 QBp.
Lemma YdBp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YfF s floor child a b ->Ybi s child msg ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->YfF t hp child a b/\Ybi t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBo s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&_&_&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[104;112;120;168] ->i<=168)by(intros i[<-|[<-|[<-|[<-|[]]]]];lia).
assert(P:forall r,YaT s hp r ->Yau owns r ->YaT t hp r).
{ intros r Row Sep;apply(Yfc s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YU in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia]. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YfF;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybi in*;rewrite !C,!M by auto;exact L.
Qed.
End QoB.
Module QadR.
Import QaH Qaa.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QaB QcA QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qib Qck Qap QcA QbQ QadF QaB QaG QoB QaJ QjU Qb2 QfP QQ Qd8.
Lemma YdBq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros G R L Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&_&Limit&_).
exists hp;apply(YdBp s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte);[intros addr Bound _;apply Heap;change(w2n hp<=scratchStart)in Limit;lia|exact Slots].
Qed.
Lemma YdBr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec:Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg ->memaddrs t=memaddrs s ->be t=be s ->code s=Yi ->globals t=globals s ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->caller_path(Ylo "frame_start")Ycj t prepared s ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros G R L Dom Byte C Gl Cur Fr Low Gap Path.
apply(YdBq s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
- exact(YdBV s t rec C Gl Cur Low ltac:(pose proof(w2n_lt child);lia)Path).
- intros off O;rewrite Gl in Cur;destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YXY s last rec C Cur Snap)as(_&Keep);injection Same as Mt _;unfold Yl;rewrite<-Mt;apply Keep;intro E;apply(f_equal w2n)in E.
pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdBs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec rv:Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg ->mapped s ->empty_word s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros G R L M Empty Ev Cur Fr Low Gap Q Run.
destruct(Yd8z s t child rec rv M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YdBq s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yl;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QadR.
Module QJy.
Import QaD Qaa.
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
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qaz Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qap Qbv Qba Qio Qbe QaJ Qau QadQ QjU QcU Qfu Qb2.
Lemma child_rows_data {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YfF s hp child a b ->YfF t hp child a b.
Proof.
intros Mem Dom Byte(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb);unfold YfF;rewrite Mem.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yh6 s t hp a Mem Dom Byte Ra)(conj(Yh6 s t hp b Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Lemma YdBt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s hp child a b ->Ybi s child msg ->YH child ->Yaj bs tx ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YfF t hp child a b/\Ybi t child msg.
Proof.
intros buf G R L Fr(Lo&Hi)Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdBo s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(O:owns buf 64)by(left;apply active_key_region).
assert(P:forall r,YaT s hp r ->Yau owns r ->YaT t hp r).
{ intros r Row Sep;apply(Yfc s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep buf 64 base len O Seg);unfold YU in Sep;lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
change(w2n buf+64<=w2n tx)in Hi.
assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;right;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YfF;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybi in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
End QJy.
Module QdJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal Qae.
Import Qdu QZ Qa7 QjU Qb2 Qaj QaJ Qbh QoB.
Definition Ydk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:=Yak s bs pl rows n bo arr tx log builder msg fence first/\ (exists hp,YfF s hp child a b) /\Ybi s child msg.
Lemma YAQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Ydk s bs pl rows n bo arr tx log builder msg fence first child a b -> (forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->Ydk t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) &L)Keys Dom Byte Heap Slots;pose proof G as(hp&_&_&_&H&Al&Limit&_).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(W:forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr)by(intros;apply Heap;change(w2n hp<=scratchStart)in Limit;lia).
split;[apply(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Limit));try assumption;apply Keys;cbn;auto|].
destruct(YdBp s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte(fun addr Bound _=>W addr Bound)Slots)as(Rt&Lt);split;[exists hp;exact Rt|exact Lt].
Qed.
Lemma Ynt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ydk s bs pl rows n bo arr tx log builder msg fence first child a b ->Ydk t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros E D B L;apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first child a b L);try assumption.
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
- intros;unfold Yl;now rewrite(f_equal fst E:memory t=memory s).
Qed.
End QdJ.
Module QUN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf QbI QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ Qag ProtectedGlobal.
Import Qdu Qfh Qmy QaV QZ Qka Qa7 QdJ.
Lemma YdBu {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first a b:Ydz Yd3m f=true ->mapped s ->YF s ev ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Yx9 _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Yd3l ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YDT p en ev _ _ addr(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en addr(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(YCw k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yao _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Yrv;try exact Fr;lia.
- intros off O;unfold Yl;apply Keep;intros i I E;apply YdI in E;[destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|change(dimword 64)with 18446744073709551616;lia|destruct I as[<-|[<-|[<-|[<-|[]]]]];reflexivity].
Qed.
Lemma YdBv {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YF s ev ->YH ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YGT s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YR8 s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read);now rewrite(proj1(YGT s t ev sp rv Ev Read Run)).
+now rewrite(f_equal snd(YR8 s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Yrv;try exact Fr;lia.
- intros off O;unfold Yl;apply Keep;intro E;destruct O as[->| ->];apply YdI in E;[discriminate|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Qed.
End QUN.
Module QadS.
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
Import QT QN QU Qam QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields QkU QaC.
Import alignment.
Import QQ Qab Qa2 Qa2i QaA8 QaA7 QxR Qix Qeu Ql3 QaZ Qbe QaK QaAD QkU QaC.
Import Parameters.
Import QaG QYh.
Definition YdBw(ev addr:word 64):=forall i,List.In i[8;16;232] ->addr<>(ev+n2w i)%w.
Definition YdBx {F}(s t:state 64 F)(ev top:word 64):=forall addr,w2n top<=w2n addr ->YdBw ev addr ->memory t addr=memory s addr.
Lemma YdBy {F}(s t:state 64 F)ev ns sp cap top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=w2n top ->evaluate(YbUq,s)=(None,t) ->YdBx s t ev top/\YF t ev/\Yl t ev 8=panSem.Word ns/\locals t=locals s/\Yl t ev 232=panSem.Word cap/\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya5 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&Base&Size).
destruct(Qix.copy_call_range s u(Var Local(strlit "ns")) (Ybc(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUs _ _ _ Sp)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt top);lia)Copy)as(Loc&Around).
pose proof(globals_check_sound _ YC2 YbUp eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YF u ev)by(unfold YF;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbT _ _ _ _ _ _(YdQ u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&B).
destruct(Ybr _ _ _ _ Base)as(Lv&Gv).
assert(Ev':YF v ev)by(unfold YF;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_&NewCap&Z).
destruct(Ybr _ _ _ _ Size)as(Lt&Gt).
split;[intros a Bound Away;rewrite Z,B by(apply Away;cbn;auto);apply Around;right;lia|].
split;[unfold YF;now rewrite Gt,Gv,Gu|split;[unfold Yl;rewrite Z;[exact New|intro E;apply YdI in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YdBz {F}(s t:state 64 F)ev sp capacity fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->evaluate(YbUu,s)=(None,t) ->YdBx s t ev top/\YF t ev/\locals t=locals s/\exists base,Yl t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*w2n capacity<=w2n top/\Yl t ev 232=panSem.Word capacity/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YbUv _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUs _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YzG bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yp9 bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YI _ _ _ _ B M).
assert(Ex:YF x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YdBy x z ev ns sp capacity top Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy&Active&Ptr&Loc&NewCap&Gl).
split;[|split;[exact Active|split;[unfold YcX;cbn[locals set_locals];rewrite Loc;apply YbUw|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcX s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Bound Away;change(memory z a=memory s a);rewrite(Copy a Bound Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QadS.
Module QuH.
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
Import QT QN QU Qam QkO QbX QcL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields QaC.
Import alignment.
Import Qaj QQ Qab Qa2 Qa2i QaA8 QaA7 Qbr QxR Qc9 QaZ Qbe QaC.
Import Parameters.
Import QaG QYh QTL Qrf QZG QOV Qnw QcL QadS.
Lemma YdC0 {F} (s t:state 64 F)ev sp cap fp top:mapped s ->YH ev ->YF s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->evaluate(YbV2,s)=(None,t) ->YdBx s t ev top/\YF t ev/\locals t=locals s/\exists base,Yl t ev 8=panSem.Word base/\scratchStart<=w2n base/\w2n base+32*YBe cap<=w2n top/\Yl t ev 232=panSem.Word(n2w(YBe cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbV2 evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbV1 YbUu,x)with(o,u)=>(o,YcX s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbV1 YbUu,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya5 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbV3 x y size eq_refl Fit Clamp)as Y.
set(n:=YBe cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,YBe;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yx y=Yx s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,YBe;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YF y ev)by(unfold YF;now rewrite G).
destruct(YdBz y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,YBe;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep&Eu&Lu&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
split;[intros a BoundA Away;change(memory u a=memory s a);rewrite(Keep a BoundA Away);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcX;cbn[set_locals locals];rewrite Lu,Loc;apply YbUw|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YdC1 {F}(s t:state 64 F)ev sp cap fp top ret:mapped s ->YH ev ->YF s ev ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdBx s t ev top/\(w2n top<=w2n ev ->exists base,Yl t ev 8=panSem.Word base/\Yl t ev 16=panSem.Word(sp+n2w 1)%w/\Yl t ev 232=panSem.Word(n2w(YBe cap)) /\scratchStart<=w2n base/\w2n base+32*YBe cap<=w2n top/\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp _(Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u cap _(Yfl x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbV6 YbV7,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbV6,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbV8 y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(YiM YbV2 eq_refl y v _ R). }
rename Body into After.
destruct(YdC0 y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbV8 y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep&Em&Loc&ns&Base&Low&Span&CapU&FpU&TopU&Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbV9 mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YI _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ybc(strlit "ev")8)=Some(ValWord ns))by(apply(Yfl mid ev 8 ns Em);[apply(Ycr mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a BoundA Away;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(Yd92 mid v ev ns sp ret Em Read Sm ltac:(unfold YBe in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a BoundA Away)|right;unfold YBe in Span;lia|apply Away;cbn;auto].
- intro Top;assert(Sz:w2n(n2w(YBe cap):word 64)=YBe cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold YBe;change(dimword 64)with 18446744073709551616;lia]).
destruct(YbV5 mid v ev ns sp(n2w(YBe cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold YBe;lia)Wid Tail)as(Gl&Ptr&CapV&Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yl in*;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
End QuH.
Module QWn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qnw QnV QZ Qaa QEN Qka Qhi QadS QuH QdJ Qes Qap Qa7.
Lemma YdC2 {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,i=168 \/i=176 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=168 \/i=176 ->YdBw ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply YdI in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yuj k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all:destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yrv;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(Yd9C s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
- intros i I;unfold Yl;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QWn.
Module QdE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak Qac Qfa Qbo Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdJ QUN QWn Qct.
Definition Ygl {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:=Ya9 s ev rec/\Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma YgQ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yj t=Yj s ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Frame(Stack&G).
assert(E:Yx t=Yx s)by(change(Yx(Yj t)=Yx(Yj s));now rewrite Frame).
split;[exact(YiU s t ev rec E Stack)|apply(Ynt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E);[exact(f_equal(@memaddrs _ _)Frame)|exact(f_equal(@be _ _)Frame)|exact G]].
Qed.
Lemma YdC3 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros E D B(Stack&G);split;[exact(YiU s t ev rec E Stack)|exact(Ynt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G)].
Qed.
Lemma YtG {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(stmt,s)=(r,t) ->YaX r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdC3 x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdBu x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdBv(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdC2(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
End QdE.
Module QadT.
Import QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QaH Qbr Qh6 Qap Qsh QdX Qch QbQ Qby Qag QaG QdJ.
Lemma YdC4 {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yfq ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YczP s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
all:pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(YnY,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yl;apply Keep;split.
+intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QadT.
Module QadU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx QaV Qfa QgH QaF Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX QadT QdE.
Theorem YdC5 {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first a b:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->Ygl z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(Yz,s)=(None,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YgQ z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YgQ z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YgQ u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdC4 entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem YdC6 {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first a b:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yz,s)=(None,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YdC5 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yl2 _ _ _ Path(Ya2 s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(YtG leaf(Ya2 s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr(YgQ s(Ya2 s op)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QadU.
Module QadV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QdT QZ Qaa QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QdE QdJ.
Lemma YdC7 {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first account storage:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YMV a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
- intros off O;unfold Yl;apply Keep;right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QadV.
Module QadW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QadD Q95 Qa1 Qbg Qc9 Qbr QadV QdE.
Lemma YdC8 {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybc(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Yfl s ev k v Ev);[apply(Ycr s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybc(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybc(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybc(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdBH(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdBJ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdBI base sp i);set(pb:=YdBI base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdBH(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdBJ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcSb _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcSb _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(Yc4 _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(Yc4 _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBK base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdBK base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdC7 s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YgQ s s6 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)WriteA)as Lu.
destruct(Ybr _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdC7 u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YgQ z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QadW.
Module QadX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaV Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ybc(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import QdE QadW.
Lemma YdC9 {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(swap_call,s)=(r,t) ->YaX r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YgQ u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdC8 en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdCA {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "item")item ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YgQ x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdC9 x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdC9 x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(YtG swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End QadX.
Module QadY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaV QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL.
Import QdE Qbh QoB.
Theorem YdCB {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YSY,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YIP s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yn;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdBp s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(YtG YUk u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdC3 z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QadY.
Module QadZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNm Qbe Qa7 QaY Q1t Q20 Q28.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVn n)].
Import QdE QadY QL0.
Lemma YdCC {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(YtG(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(YtG(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
exact(YdCB u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem YdCD {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdCC en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A Size(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdC3 u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QadZ.
Module Qw4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbe Qa7 QDb.
Definition YdCE b:= ((144<=?b) && (b<=?159)) ||YdBU b.
End Qw4.
Module Qada.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbs QbN Qt7 QbX.
Open Scope N_scope.
Import Qa9x.
Definition YdCF(G:YbRb)(e:exp 64):bool:=match e with|RField 0(Var Local k)=>match FLOOKUP G k with Some(Comb(One::_))=>true|_=>false end|_=>YbRe G e end.
Lemma YdCG {F} G e(s:state 64 F)v:YbRc G s ->YdCF G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YdCF;destruct e;try solve[intros;eapply YbRf;eassumption].
destruct n;[|intros;eapply YbRf;eassumption].
destruct e;try solve[intros;eapply YbRf;eassumption].
destruct v0;[|intros;eapply YbRf;eassumption].
destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh as[|xs|];try discriminate;destruct xs as[|a xs];try discriminate;destruct a;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YLC in Env;destruct(FLOOKUP(locals s)m)as[val|]eqn:Read;[|discriminate];injection Env as S.
destruct val as[w|vs|nm fs];try discriminate;destruct vs as[|w vs];try discriminate.
cbn[shape_of list.MAP]in S;injection S as Sw _.
cbn[eval]in E;rewrite Read in E;replace(0<?list.LENGTH(w::vs))with true in E by(symmetry;apply N.ltb_lt;unfold list.LENGTH;cbn;lia);change(Some w=Some v)in E;injection E as ->;exact(YfI _ Sw).
Qed.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Fixpoint projection_store_scope(known:YbRb)(p:prog 64):bool:=match p with|Seq a b=>shape_checked a&&projection_store_scope known a&&projection_store_scope known b|If _ a b=>projection_store_scope known a&&projection_store_scope known b|Dec k sh _ b=>projection_store_scope(known|+ (k,sh))b|DecCall k sh f _ b=>allow f&&projection_store_scope(known|+ (k,sh))b|Store a e=>negb(mark p) ||YdCF known e|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YdCH {F} p:forall known,projection_store_scope known p=true ->forall(s t:state 64 F)a e,code s=Yi ->YbRc known s ->reached p s(Store a e)t ->mark(Store a e)=true ->forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;try solve[exfalso;pose proof(YaR mark allow closed _ _ _ _ C Q At);congruence];destruct(Ya3 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;cbn[projection_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply YfE;eassumption|apply(YbRd _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YdCG _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply YfE;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end; [eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaR mark allow closed _ _ _ _(YfE _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply YfE;eassumption|eapply YbRd;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End Qada.
Module Qadb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QdT QZ Qaa QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QdE QdJ.
Lemma YdCI {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first account storage:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr A Width((V&C&B&Stack) &G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YMV a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
- intros off O;unfold Yl;apply Keep;right;rewrite !Off by lia;lia.
Qed.
End Qadb.
Module Q4o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qbf Qaj Qdx QbK Qbk Qaq Qac.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaves:forall q,leaf q=true ->Yez root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YdCJ p:Yfm leaf allow p=true ->Yez root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yez root start Lift p).
{ refine(YAr root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;destruct(Run q x r t At E)as(D&B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q Pass x r t At Px E Flow)(conj D(conj B eq_refl))).
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Q4o.
Module Qadc.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak QbK Qaq Qac Qfa Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdJ QUN QWn Qdx Qbf Qat QdE Q4o.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(a b:table_instance).
Let P:=fun x:state 64 F=>Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma YdCK:mapped start ->YH ev ->forall site f args,YcN f=true ->YJ site f args ->YcR root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdBu x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdBv(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdC2(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YdCL(leaf:prog 64->bool)fuel:mapped start ->YH ev -> (forall p,leaf p=true ->Yez root start P p) ->forall p,Yfm(fun q=>leaf q||Yeo(effect_function YcN fuel)q) (YFY(effect_function YcN fuel))p=true ->Yez root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdC3 x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YdCJ root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YtG q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(Yqm root start P T YcN(YdCK M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End Qadc.
Module Qadd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcf Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam Qfx Qgu Qfa Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import QdE Qada Qadb Qadc Qdx Qav Qcf.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>match frame_offset addr with Some w=>bool_decide(w=n2w 0) &&bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydz(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaD jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:Yfm(fun q=>jump_dest_write q||Yeo(effect_function YcN 2)q)(YFY(effect_function YcN 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(YfP(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with|-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with|-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W&D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _|- _=>unfold frame_offset in A;repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Theorem YdCM {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow.
refine(YdCL _ s ev rec bs pl rows n bo arr tx log builder msg fence first a b jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YdCI x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first a b Fr(YdQ x _ ev 0 Ev)_ Live E).
exact(YdCH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qadd.
Module QAz.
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
Import QT QN QU Qax QkO QaA QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qa2 Qa2i QaA8 QaA7 QxR Qbe Qex Qad QmC QpL QaFe QaAT Qbf.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Definition YdCN:prog 64:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition YdCO:prog 64:=match YdCN with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition YdCP:prog 64:=match YdCO with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YdCQ {F} (s t:state 64 F)hp ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YdCN,s)=(Some(panSem.Return ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCO,x)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YPK).
pose proof(Yawq s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMW _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(Yd8 entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdCR {F} (s t:state 64 F)dst mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->w2n dst+32<dimword 64 ->evaluate(YdCO,s)=(Some(panSem.Return ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\Yeh s x(w2n dst)32/\ evaluate(YdCP,x)=(Some(panSem.Return ret),z) /\Yx t=Yx z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdCO with Seq ?p ?q=>destruct(YdO p q s t ret(fun a b w R=>YnG p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVv s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YdO p q entry z ret(fun a b w R=>YnG p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVx entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdCS {F} (s t:state 64 F)hp ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YdCN,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCO,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap E;destruct(YbuV _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YPK).
pose proof(Yawq s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMW _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(YbuV _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(Yd8 entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdCT {F} (s t:state 64 F)dst mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->w2n dst+32<dimword 64 ->evaluate(YdCO,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),be x=be s/\mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\Yeh s x(w2n dst)32/\ evaluate(YdCP,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in YdCO with Seq ?p ?q=>destruct(YbuW(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVv s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbuV _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YbuW(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVx entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QAz.
Module Qade.
Import Base Classical.
Import panLang.
Import Qdx.
Section Nodes.
Variable leaf:prog 64->bool.
Variable callee:funname->bool.
Lemma YdCU p:leaf p=true ->Yfm leaf callee p=true.
Proof. intros H;destruct p;cbn[Yfm];now rewrite H. Qed.
Lemma YdCV k sh f args q:callee f=true ->Yfm leaf callee q=true ->Yfm leaf callee(DecCall k sh f args q)=true.
Proof. intros F Q;cbn[Yfm];destruct(leaf _);[reflexivity|now rewrite F,Q]. Qed.
Lemma YdCW p q:Yfm leaf callee p=true ->Yfm leaf callee q=true ->Yfm leaf callee(Seq p q)=true.
Proof. intros P Q;cbn[Yfm];destruct(leaf _);[reflexivity|now rewrite P,Q]. Qed.
Lemma YdCX k sh e q:Yfm leaf callee q=true ->Yfm leaf callee(Dec k sh e q)=true.
Proof. intros Q;cbn[Yfm];now destruct(leaf _). Qed.
End Nodes.
End Qade.
Module Qadf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QZ Qaa Qfx Qgu QaV Qfa QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qbe Qa7.
Import QdE Qbh QoB QAz.
Example calldata_end_checked:Yeo(effect_function YcN 2)YdCP=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdCY {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YdCN,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Live Run Good;pose proof Live as((V&C&B&Stack) &G& (floor&Rows) &Links).
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCO,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCQ s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCS s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)32/\evaluate(YdCP,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCR x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCT x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YIP s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+unfold Yn;now rewrite Gl.
+lia.
+now rewrite(proj2 Mu),(proj2 M).
+congruence.
+intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YdBp s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru&L);split;[exists hp;exact Ru|exact L]. }
pose proof(YtG YdCP u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
apply(YdC3 z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qadf.
Module Qadg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qac Qfa Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbe Qa7.
Import QdE QAz QaZ Qade Qadc Qadf QYh Qdx Qm9.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=YdCN)then true else false.
Local Definition data_leaf p:=chosen_calldata p||Yeo(effect_function YcN 2)p.
Local Definition data_call:=YFY(effect_function YcN 2).
Lemma calldata_load_checked:Yfm data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdCV;[vm_compute;reflexivity|apply YdCW].
- apply YdCU;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YdCX,YdCV;[vm_compute;reflexivity|].
change(Yfm data_leaf data_call YdCN=true);apply YdCU;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdCN,s)<>(None,t).
Proof.
intro E;unfold YdCN in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUv _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUv _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya5 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUv _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(YapT p eq_refl u z3 E4)end.
Qed.
Theorem YdCZ {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaX r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in*.
refine(YdCL prog s ev rec bs pl rows n bo arr tx log builder msg fence first a b chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YdCY x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first a b(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good||contradiction.
Qed.
End Qadg.
Module Qadh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdE QfQ.
Lemma YdCa {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first a b: (exists cost,Ygr op dispatcher=Some(cost,Some(Ykv f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->Ygl z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(Yl2 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Ykv in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(YgQ u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(YgQ u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qadh.
Module QMZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaV QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU Qbe Qa7 Q1t QUv QDb QdE QadU QadX QadZ Qw4.
Theorem YdCb {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdCA en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(YdC3 u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YI _ _ _ _ Run M)),(proj2(YI _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem YdCc {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first account storage:YdCE b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yz,s)=(None,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold YdCE,YdBU in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A&B);apply N.leb_le in A,B.
apply(YdC5 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdCb b(Ya2 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(YgQ s(Ya2 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(YdC6 s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
apply(YdC5 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YdCD b(Ya2 s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(YgQ s(Ya2 s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
Qed.
End QMZ.
Module Qadi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdE QadU Qadd Qadg Qadh QMZ Qw4.
Definition YdCd b:=((b=?53) ||(b=?86) ||(b=?87))%bool.
Definition YdCe b:=YdCd b||YdCE b.
Theorem YdCf {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first a st:YdCe b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a st ->evaluate(Yz,s)=(None,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a st.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(YdCc s t ev rec b bs pl rows n bo arr tx log builder msg fence first a st Old Fetch M Fr Low Gap Live Call)].
apply(YdC5 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya2 s(n2w b))in*.
pose proof(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
unfold YdCd in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(YdCa en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdCZ entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(YgQ en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdCa en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdCM false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(YgQ en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
- apply(YdCa en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;match goal with|- context[FLOOKUP Yi ?f] =>match goal with|- _=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;apply(YdCM true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(YgQ en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End Qadi.
Module QNh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbe Qa7 QdE QadU QVB Qadi.
Definition YdCg {F}(s:state 64 F)(op:word 8):=YdCe(w2n op)=true \/(Yd9M(w2w op)=true/\eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem YdCh {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first account storage:YdCg s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yz,s)=(None,t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros[Static|(Pop&Empty)]Fetch M Fr Low Gap Live Call;[exact(YdCf s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)|].
apply(YdC5 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya2 s(w2w op))in*.
pose proof(proj2(Yd9N en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(YgQ s z ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq Live).
Qed.
End QNh.
