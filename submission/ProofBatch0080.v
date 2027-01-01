From Candidate Require Import ProofBatch0070 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0000 ProofBatch0012 ProofBatch0061 ProofBatch0046 ProofBatch0023 ProofBatch0001 ProofBatch0007 ProofBatch0024 ProofBatch0002 ProofBatch0013 ProofBatch0034 ProofBatch0039 ProofBatch0047 ProofBatch0006 ProofBatch0065 ProofBatch0056 ProofBatch0003 ProofBatch0011 ProofBatch0072 ProofBatch0036 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0038 ProofBatch0052 ProofBatch0041 ProofBatch0068 ProofBatch0057 ProofBatch0078 ProofBatch0079 ProofBatch0067 ProofBatch0040 ProofBatch0043 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0071 ProofBatch0076 ProofBatch0077 ProofBatch0074 ProofBatch0055 ProofBatch0020 ProofBatch0060 ProofBatch0059 ProofBatch0063 ProofBatch0022 ProofBatch0035 ProofBatch0019 ProofBatch0062 ProofBatch0037 ProofBatch0010 ProofBatch0049 ProofBatch0075 ProofBatch0042 ProofBatch0050 ProofBatch0073 ProofBatch0058 ProofBatch0064 ProofBatch0066.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require combin.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.
Module Qb8C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QdW Qb8 QdG Qai1 Qcg QQ Qah QJ QN QT Qab QY Qai Qan Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 QaoJ QfU QbG Qfw Qad Qae.
Theorem YezF input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj b/\ (first=sys \/Y3b Yk7 b Yon first sys) /\ sourceBase<=w2n bs/\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\YGU first bs pl rows n bo arr/\ w2n YG<=w2n bs/\w2n(YD bs)+64<=w2n arr+128/\ initialized_builder_tables first lo buf builder_rows/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ 88<=w2n lo/\sourceBase<=w2n lo/\Yn first hp/\w2n buf+64<=w2n hp<=w2n Yy.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
destruct(Ycxi input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&At&First&Same&Which&J&W&Key&Hb&Block&Builders).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
pose proof(Ycxr b first hdr bs pl rows n bo arr Same W Block Key Hb(Ym4 input ctxt s0 k first _ first D Root(reached_root _ _))J Builders)as Prepared.
destruct(Ydsy input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&wslo&hi&base0&r&Site&_&H&Layout&O).
pose proof(Yfo start b b0(proj1 M)At Site)as<-.
destruct Layout as(_&_&Front&Early&_&Ws&_&Base&_);destruct W as(_&B&_&_&Rlo&Rend&_).
rewrite B in Base;injection Base as<-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo&buf&hp&Earlier&Ptr&Al&Size&Buf&Built).
destruct J as(h&key&log&rec&tab&_&_&_&_&_&_&_&Sep&_).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qb8C.
Module Qb8D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QdW Qb8 QdG Qai1 QQ Qah QJ QN QT Qac Qab QY Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfw Qad Qae QbV QLn QLc QKY Qb8C.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QLI.
Definition YezG {F}(start first:state 64 F)lower lo buf:=YeNV sys_body first first lo buf(strlit "process_message_call") \/ (exists previous,lower=previous+1/\YeNp start first lower lo buf).
Theorem YezH input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first lo buf,reached QG.entry_call start YaO b/\reached YaO b sys_body first/\ Yj first=Yj b/\(first=sys \/Y3b Yk7 b Yon first sys) /\ initialized_builder_tables first lo buf builder_rows/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ sourceBase<=w2n lo/\(exists hp,Yn first hp/\w2n buf+64<=w2n hp<=w2n Yy) /\ forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->YezG start first lower lo buf ->exists before last,reached sys_body first YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\Yj fin=Yj last/\YG5 first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(YezF input ctxt s0 k sys lower D Sys Cut U P)as(b&first&bs&pl&rows&n&bo&arr&lo&buf&hp&At&First&Same&Which&Low&Bs&Prepared&Front&Key&Builder&Buf&Lo&BaseLo&H&Size).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Init:YG5 first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run[Msg|(prev& -> &Sites)].
- exact(YeNk input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(YeNw input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qb8D.
Module Qb8E.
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
Import QaM Qar QvB Qav QG QbI QkC Qaq Qch QiP QBW Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci Qoz.
Import alignment.
Import QbV Qfe Qfj Qdr Qc7 Qpa QbI QaS.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YezI(p:prog 64):=match p with|Seq(panLang.Call(Some(None,None))f[])_=>bool_decide(f=strlit "incorporate_tx_into_block") |_=>false end.
Lemma YezJ:forallb(YaF YezI YmW)(functions guestAst)=true/\ forallb(YaF YezI YjX)(functions guestAst)=true/\ forallb(YaF YezI writer_family)(functions guestAst)=true/\ check_marks[]sys_body=true/\Yg5 sys_body=true/\excludes_site YmI YmR sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YezK:YezI YeJ=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem YezL {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YeJ s ->lower<=clock s ->YZ s.
Proof.
intros M B U P At Time;destruct YezJ as(W&I&_).
refine(Yli YezI start s _ lower W I eq_refl eq_refl _ _ _ M B U P YezK At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YezM {F}(first before:state 64 F)low:code first=Yi ->YaK low(globals first) ->reached sys_body first YeJ before ->YaK low(globals before).
Proof.
intros C Init At;destruct YezJ as(_&_&Table&Marks&Pure&No).
assert(NoInit:forall q y args,reached sys_body first q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:Ybdu sys_body first low 0).
{ apply(Ybdx sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(Ybdq sys_body first lower(Ylf low)C(Y2o sys_body first low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybdq sys_body first 0(Ylf low)C(Y2o sys_body first low C NoInit 0 Saved)YezI Table Init Pure _ _ At YezK(N.le_0_l _)).
Qed.
End Qb8E.
Module QFx.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfw Qae QLn QLc QKY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8D Qb8E QGE Qcy Qb58 Qb88 Qa8 QcA Qau Qb2 Qat.
Definition YzX {F}(s:state 64 F):=forall hp ac st,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ac)) ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq st)) ->YaD s hp ac ->YaD s hp st ->builder_indices_apart ac st.
Example system_account_index_name:forallb(Qag.entry_ok(Yag false)QeD.YhP)(functions guestAst)=true/\ keeps_key(Yag false)QeD.YhP sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YezN {F}(s t:state 64 F)lo buf(hp top:word 64)p:code s=Yi ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->Y85 lo buf s t ->memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->YzX t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(YesZ s lo buf hp Low Fit Built)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Move:forall r,YaD s hp r ->(forall b n,YV r b n ->w2n lo<=w2n b/\ w2n b+n<=w2n buf) ->YaD t top r).
{ intros r(Base&W&Wide&Live)Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold YC in Cell;apply Keep;lia. }
pose proof(Sa(Yq ac)88(or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss(Yq st)88(or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:YaD t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:YaD t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(Yai _ _(proj1 system_account_index_name)_ _ _ _ C(proj2 system_account_index_name)At)),Na in N0.
rewrite(proj1(YeNJ s t p C At)),Ns in N1.
assert(a=ac)by(apply(Ya9 t h top a ac(YaQ t h a R0)(YaQ t top ac Ar));now injection N0).
assert(b=st)by(apply(Ya9 t h top b st(YaQ t h b R1)(YaQ t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End QFx.
Module QQF.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QFx Qb89 QBY Q0x QW0 Qb88 Qau Qb2 Qae Qbu QZ Qat.
Open Scope N_scope.
Lemma Y5i {F}(s t:state 64 F):YNr s t ->YrI s t ->YzX s ->YzX t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0&H&R&G);destruct(St h b P M B)as(h1&H1&G1&R1).
unfold Yn in H,H1;rewrite H in H1;injection H1 as<-;exact(Old h0 a b H G G1 R R1).
Qed.
Definition Ys4 {F}(s:state 64 F)bs:=YzX s/\ Yez9 s(Y8(memory s)bs 72).
Lemma YezO {F}(s t:state 64 F)bs:YrI s t -> (forall h item,Yn t h ->YaD t h item ->Yl t bs 72=Word(Yq item) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq item)) ->forall W,YCl s bs W ->forall b len,YV item b len ->W b len) -> (exists tab,Yl t bs 72=Word tab) ->Ys4 s bs ->Ys4 t bs.
Proof.
intros Origin Advance(tab&Cell) (Names&Block).
assert(Transfer:forall h st r,Yn t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st)) ->YaD t h st ->YaD t h r ->(Yl t bs 72=Word(Yq r) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0&H&N&Ready).
intros b len c k S T.
refine(Advance h r P Rr Select(fun b len=>forall c k,YV st c k ->YU b len c k)_ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:Yq ac=Y8(memory s)bs 72)by(change(Yq ac=theWord(Yl s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A(or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(Yq r=theWord(Yl t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End QQF.
Module Qb8F.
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
Import QDs Qau Qa8 Qae Qa0 Qdi QbC QaT Qbl QZ QQ QG QJ QY Qab Qac QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4B Q5c QIz Qab QaT QU Qb7n Qj9 QcX.
Import SourceSemantics Parameters.
Import Qb7o QVb Qcb QcY Qan Qah Qai QaV Qb7q Qb7n Q5c Qj9 Qb7s Qlt Qau Qae Qb7w Qb7x Qb7y Qb7l Qb80 QNh Q0x QPu QCV Qb85 Qb8A Qb8B QQF QBY Qbu Qb89.
Lemma YezP {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->exists tab,Yl s bs 72=Word tab.
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&Rows&_).
destruct(Ybq s bs _ _ YaJ Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&_& (S&_)).
exists(Yq q);exact(proj2 S).
Qed.
Lemma YM5 {F}(s t:state 64 F)bs:Yj t=Yj s ->Ys4 s bs ->Ys4 t bs.
Proof.
intros E(A&B);split;[exact(Y5i s t(YEq s t E)(YDI s t E)A)|].
change(Yez9 t(Y8(memory(Yj t))bs 72));rewrite E;exact(YezC s t _ E B).
Qed.
Theorem YezQ input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaD s h r ->Yl s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz X s dir packet) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiE s aw addr ->YOG s dir buf ->Ys4 s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrI s t/\YOG t dir buf/\ Ys4 t bs/\ Y8(memory t)tx 40=Y8(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj5 s bs tx msg owns X ->Yj5 t bs tx msg owns Y) /\YNr s t/\Yeyq t bs Y/\YdZ t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ymz Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqn block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YDI s t Eq)|]. split;[exact(YezB s t dir buf Eq Span)|split;[exact(YM5 s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Y8(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YUo s t bs tx msg owns X Eq)|];split;[exact(YEq s t Eq)|split;[exact(Yeyr s t bs X Eq Cover)|]];exact(YJY s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YJY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiE en aw addr)by(change(YiE(Yj en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yn en h ->YaD en h r ->Yl en bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yn(Yj en)hp)in Hp;now rewrite Entry in Hp|change(YaD(Yj en)hp r)in R;now rewrite Entry in R|change(Yl(Yj en)bs 72=Word(Yq r))in S;now rewrite Entry in S]. }
destruct(YezD en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(YezB s en dir buf Entry Span)(proj2(YM5 s en bs Entry InitialSep))Exec)as(OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 k out before _ D Root To),<-(Ykv input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yed fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(Yeyi en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yed en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(Yeyk input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(Yeyl input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YezE input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YJY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(YezB fin before dir buf Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Ys4 fin bs)by(exact(conj(Y5i en fin Am OriginM(proj1(YM5 s en bs Entry InitialSep)))ApartM)).
assert(SepW:Ys4 last bs).
{ apply(YezO before last bs OriginW);[|exact(YezP last bs tx msg fence first owns(proj1 Done))|exact(YM5 fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split;[exact(YFV s en _(YDI s en Entry) (YFV en fin _ OriginM(YFV fin before _(YDI fin before Next) (YFV before last _ OriginW(YDI last t Exit)))))|].
split;[exact(YezB last t dir buf Exit SpanW)|split;[exact(YM5 last t bs Exit SepW)|split]].
{ change(Y8(memory(Yj t))tx 40=Y8(memory(Yj s))tx 40);rewrite Exit,<-Entry;change(Y8(memory last)tx 40=Y8(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(YeyX en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yed fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YUo s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YUo last t bs tx msg owns Y Exit).
exact(Yeyo input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yed fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YUo fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YBA s en t(YEq s en Entry)(YBA en fin t _(YBA fin before t(YEq fin before Next)(YBA before last t _(YEq last t Exit))))).
- exact(Yeyi en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yed en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(Yeyk input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yed fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(Yeyr last t bs Y Exit);intros hp r H R S.
destruct(Yeyl input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Yr5 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yed fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(Yeyr fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YJY last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
End Qb8F.
Module Qb8G.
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
Import Qae Qau QaP QbV Qcz QG QQ QT QN QJ Qaf QY Qab QU QeN QdB Qav4 Qat2 Qeg.
Open Scope N_scope.
Import QaT Qas QeN QbO QaK Qd6 QZ Q6G QQd Qkx QV3 QazN Qauu Qfy Qb2 QazL Qag QwM Qfr Qlt Qb7M Qa8 QCV.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YezR {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdZ u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X u dir packet) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yn8 x u tx ->YdZ z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(Y98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(YeZA start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybi u h r/\Yl u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYu start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYv x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y23)by(change(List.In cmd(map snd Yst));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeCV cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(proj1 Next)|].
eapply YeZ2;[exact Cat|exact Dom|exact Byte|exact(Yap _ _ vector_index_closed(cmd,u)Code(Ks false)_ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep((Packet&Warm) &Storage&ix&Named&Width&Ready&Safe).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeZ8 u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yexq start en u z cmd h dir parts records zones rv X packet Body M Base Root(reached_trans _ _ _ _ _ _ Build Here)Storage Dir ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End&Done).
destruct(YeYz start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(YeZ1 u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(YeZ5 u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|split;[exact Width|split]].
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 u z h top _ _ _(table_lanes ix)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a(Safe p len S)C).
+intros p len S;exact(YZt h _ _ _ _ _ _ _ _(Safe p len S)(proj2(Ydo u h ix p len Ready S))Step).
Qed.
End Qb8G.
Module Qb8H.
Import QBY.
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
Import Qat Qae Qaa Qau QaP QbV Qcz QG QQ QT QN QJ Qaf QY Qab QU QdB Qav4 Qat2 Qeg.
Open Scope N_scope.
Import QaT Qas QaK Qd6 QZ Q6G QQd QazN Qauu Qfy Qb2 QazL Qag Qfr Qlt Qa8 QCV QFU Qb8G QPu Qbu.
Theorem YezS {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Yst ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdZ u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X u dir packet) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yn8 x u tx ->YOG u dir buf ->YrI u z/\ YOG z dir buf/\Y8(memory z)tx 40=Y8(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybi u h r/\Yl u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYu start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYv x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y23)by(change(List.In cmd(map snd Yst));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeCV cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeZ8 u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yez0 start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yez3 u z hp top ix H Named Ready60 ltac:(rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(Yeyu z dir buf top ix);[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(YeYz start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold Y8;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia].
Qed.
End Qb8H.
Module QDA.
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
Import Qae Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import QaT Qas Qcy QcA Qfy Qb2.
Import SiteTracker.
Import Qlt Qb7l Qb8F QPu QCV Qb85 Qb8A QQF QBY Qbu.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq st)) ->YaD s hp st ->forall b len,YV st b len ->X b len.
Lemma YezT {F}(s t:state 64 F)(X Y:word 64->N->Prop):YrI s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h&P&G&Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qb81 Qb7a.
Lemma YezU {F}(s:state 64 F)dir buf packet:Yeys s dir buf packet ->named_storage_index_covered s(YW3 s dir buf packet).
Proof.
intros(h&ix&H&Named&Width&Ready&Guard)hp st P N R b len Seg.
assert(st=ix)by(apply(Ya9 s hp h st ix(YaQ s hp st R)(YaQ s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition YPN {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=YdZ u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X u dir packet) /\ YOG u dir buf/\Ys4 u bs/\w2n buf<=w2n(Y8(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YezV {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj v=Yj u ->YPN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YPN v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YJY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(YezB u v dir buf E Span)|split;[exact(YM5 u v bs E S)|]]].
split;[change(w2n buf<=w2n(Y8(memory(Yj v))tx 40));now rewrite E|exact(YezT u v X X(YDI u v E)(fun _ _ H=>H)Cov)].
Qed.
End QDA.
Module Qb8I.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU.
Import finite_map.
Import QaK Qbi Qab Qat QNh QaQ QlP Qau QbC QcA Qcy QaT Qbl Qae QZ Qb2 Qb6Z QJ QQ QG QzR Qad Qa8 QaP.
Open Scope N_scope.
Lemma YezW(base other:word 64)len size(X:word 64->N->Prop):8<=len ->w2n base+len<=dimword 64 ->0<size -> (forall a,YC base len a ->exists b n,X b n/\YC b n a) -> (forall b n,X b n ->YU b n other size) ->YU base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover(n2w x)ltac:(unfold YC;rewrite B;unfold x;lia))as(p&cap&Own&Word).
specialize(Away p cap Own);unfold YC in Word;rewrite B in Word;unfold x in Word;unfold YU in*;lia.
Qed.
Lemma YezX {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:Y7 s bs tx msg fence first region ->Yj5 s bs tx msg region X ->Yn s hp ->Ybi s hp r ->Yl s bs 72=Word(Yq r) ->YaD t top st ->Yav X st ->Yav(YV r)st.
Proof.
intros(h&os&fs&ws&P&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Cover H R Field Ready Apart.
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ybq s bs _ _ YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&E& (_&Slot) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya9 s hp hp q r(proj1(proj1 Gr q J))R);change(Yl s bs 72=Word(Yq q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L&W&Wide&Live);destruct Ready as(Lt&Wt&Sz&Ct).
intros b n c k Seg Other;destruct(YcI s hp _ _ _ _ Live L Wide b n Seg)as(_&Mn&Fit).
pose proof(YhM t top _ _ _ _ Ct Lt Sz c k Other)as(_&Mk&_).
apply(YezW b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.
Definition YezY {F}(s:state 64 F)row:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s hp ix ->Yav(YV row)ix.
Lemma YezZ {F}(s t:state 64 F)row:Yj t=Yj s ->YezY s row ->YezY t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(Yn(Yj t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq ix)))in N;now rewrite E in N|change(YaD(Yj t)h ix)in R;now rewrite E in R].
Qed.
Theorem Yeza {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached QG.entry_call initial(Yh1 true)s ->Yn s hp ->alignment.aligned 3 hp ->w2n hp<=w2n Yy ->Parameters.sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->Ya s(mlstring.strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->YBn s hp buf X ->Y7 s bs tx msg fence first region ->Yj5 s bs tx msg region X ->Ybi s hp r ->Yl s bs 72=Word(Yq r) ->evaluate(Yh1 true,s)=(Some(panSem.Return ret),t) ->YezY t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(Yewo initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&P&A&Grow&next&Name&Width&Ready&Apart) &_).
intros h ix _ N Ri;assert(ix=next)by(apply(Ya9 t h top ix next(YaQ t h ix Ri)(YaQ t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(YezX s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k(or_introl Z)Seg).
Qed.
End Qb8I.
Module Qb8J.
Import QVG.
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
Import Qae Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT QbC Qas Qbl QaK Qcy QZ QcA Qfy Qb2 QaC.
Import Qfr SiteTracker.
Import Qb7l QNh Qxk Q0d QUi Qb7X Qa8.
Theorem Yezb {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydg s bs tx buf arr msg owns X -> (forall spec,List.In spec(block_rows++[YaJ]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p,((exists os fs ws,List.Forall2(YaV s bs)(block_rows++[YaJ])os/\List.Forall2(YaV s tx)tx_rows fs/\List.Forall2(YaV s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq p))) ->Yl s bs 72<>Word(Yq p) ->YRj s t(Yq p)) -> (forall hp top r q,Yn s hp ->Yn t top ->YaD s hp r ->YaD t top q ->Yl s bs 72=Word(Yq r) ->Yq q=Yq r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Ydg t bs tx buf arr msg owns(Yg3 s t X).
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest) (_&top&ps&rs&zs&oldt&fresht&it&Pt&Dt&Bt&Tt&Gt&StrongT&RestT) ((Key&TxCoverage) &Buf&Prefix&Index&Cover)Bs Tx Msg NameEq Peer Reloc.
set(Y:=Yg3 s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ YaJ B Member)as(xs&mark&ys&E&Slot&_).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _(or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(Yl s bs 72=Word(Yq mark))in Field.
destruct(Ybq t bs _ _ YaJ Bt Member)as(xs1&qt&ys1&E1&SlotT&_).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _(or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(Yl t bs 72=Word(Yq qt))in FieldT.
pose proof(Bs YaJ Member)as Bs72;change(Yl t bs 72=Yl s bs 72)in Bs72.
assert(Eq:Yq qt=Yq mark)by congruence.
assert(CoverMark:forall h q,Ybi t h q ->Yq q=Yq mark ->forall b len,YV q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(Ya9 t h top q qt Q(YaQ t top qt Rt));congruence).
subst q;exact(Yey3 s t hp top X mark qt H Pt Rt Eq(Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(YAr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq p))) ->Ybi s hp p ->Ybi t h q ->Yq q=Yq p ->q=p \/forall b len,YV q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(Yq p=Yq mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(YG8 s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:Yj5 t bs tx msg owns Y)by(exact(YeyV s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J))Q Eq))).
refine(conj(conj(Ext _ _ Key)_)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(Ybq s tx _ _ sp Tr InS)as(us&p&vs&Ex&Fs&_).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(Yl s tx 40=Word(Yq p))in F0.
pose proof(Tx sp InS)as Same;change(Yl t tx 40=Yl s tx 40)in Same.
destruct(Class p q h(or_introl J)P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q[Post|Post].
+apply(CoverMark h q(YaQ t h q Q));congruence.
+assert(EqI:Yq q=Yq ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(YaQ s hp ix Ready)(YaQ t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End Qb8J.
Module Qb8K.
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
Import Qae Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT Qas Qbl Qcy QZ QcA Qfy Qb2 QaC.
Import Qfr SiteTracker.
Import Qb7l Qxk Q0d QUi Qb7X Qa8 Qb8J Qas2.
Theorem Yezc {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydg s bs tx buf arr msg owns X -> (forall spec,List.In spec(block_rows++[YaJ]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p,((exists os fs ws,List.Forall2(YaV s bs)(block_rows++[YaJ])os/\List.Forall2(YaV s tx)tx_rows fs/\List.Forall2(YaV s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq p))) ->Yl s bs 72<>Word(Yq p) ->YRj s t(Yq p)) ->Yn s cap ->Ypr s cap bo output bs row -> (exists top q,Yn t top/\Yq q=Yq row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Ypr t top bo output bs q) ->Ydg t bs tx buf arr msg owns(Yg3 s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top&new&Pt&Addr&Loc&Ret).
apply(Yezb s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold Yn in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_& (_&Field0) &_&_&_&Ready&_).
assert(r=row)by(apply(Ya9 s cap cap r row(YaQ s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_&_&_&_&_&ReadyT&_).
assert(q=new)by(apply(Ya9 t h top q new(YaQ t h q Qi)ReadyT);congruence);now subst q.
Qed.
End Qb8K.
Module Qb8L.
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
Import Qat Qae Qaa Qau QaP QQ QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT Qas Qbl QZ Qfy Qb2 QaC.
Import Qfr SiteTracker.
Import Qb7l Qxk Q0d Qa8 QeD QlP Qdi Qb8K Qas2 Qb7X Qag.
Definition Yezd {F}(s:state 64 F)bs tx msg b len:Prop:= (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/exists p,b=Yq p/\len=88/\Yl s bs 72<>Word b/\ ((exists os fs ws,List.Forall2(YaV s bs)(block_rows++[YaJ])os/\ List.Forall2(YaV s tx)tx_rows fs/\List.Forall2(YaV s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:forallb(Qag.entry_ok(Yag false)YhP)(functions guestAst)=true/\ keeps_key(Yag false)YhP(Yh guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yeze {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:mapped s ->evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ydg s bs tx buf arr msg owns X ->Ycd(Yezd s bs tx msg)s t ->Yn s cap ->Ypr s cap bo output bs row -> (exists top q,Yn t top/\Yq q=Yq row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Ypr t top bo output bs q) ->Ydg t bs tx buf arr msg owns(Yg3 s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h&os&fs&ws&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Word:forall p len off,Yezd s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->Yl t p off=Yl s p off).
{ intros p len off Reg Bound Fit;unfold Yl;apply(Keep p len _ Reg);unfold YC;rewrite Yo by lia;lia. }
eapply(Yezc s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate||reflexivity.
- destruct storage_index_keeps_account_index as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(Yq p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qb8L.
Module Qb8M.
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
Import Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import QaT QbC Qas Qbl Qcy QZ QcA Qfy Qb2.
Import Qfr SiteTracker.
Import Qb7l Q0d Qa8 QlP Qb8L Q0x.
Lemma Yezf {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ycd(Yezd s bs tx msg)s t ->YNr s t.
Proof.
intros(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Span&Name&Width&Start&Ready&_)Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ YaJ Bl Member)as(xs&mark&ys&E&Slot&W&Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:Yl s bs 72<>Word(Yq ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(Yl s bs 72=Word(Yq mark))in Field.
assert(mark=ix)by(apply(Ya9 s hp hp mark ix(proj1(proj1 G mark Im))(YaQ s hp ix Ready));congruence).
subst mark;change(Yau ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(YG8 s t hp h ix q(YaQ s hp ix Ready)(YaQ t h q R));[congruence|].
intros a C;apply(Keep(Yq ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qb8M.
Module Qb8N.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb8I QQF Qb88 Q0x QaK Qcy QcA Qau QZ Qae Qb2 Qa8.
Open Scope N_scope.
Theorem Yezg {F}(s t:state 64 F)bs hp top ix next old q:Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s hp ix ->Yl s bs 72=Word(Yq old) ->YaD s hp old ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq next)) ->YaD t top next ->Yq next=Yq ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->Yl t bs 72=Word(Yq q) ->Ybi t top q -> (q=old \/YezY t q) ->YNr s t ->Ys4 s bs ->Ys4 t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st)) ->YaD t h st ->st=next).
{ intros h st N R;apply(Ya9 t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0&P0&Ra0&Na0);unfold Yn in P0,P;rewrite P in P0;injection P0 as<-.
apply Yez7;apply(Yez8 s t hp top ix a next Ra0 Rnext Loc Move).
exact(Yez7 a ix(Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yq r=theWord(Yl t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Ya9 t h top r q(YaQ t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yez7;apply(Yez8 s t hp top ix old next Rold Rnext Loc Move).
apply Yez7;apply(Block hp ix old P Nx Rx Rold);change(Yq old=theWord(Yl s bs 72));now rewrite Read.
Qed.
End Qb8N.
Module QzW.
Import QVG.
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
Import Qat Qae Qaa Qau QaP QT QJ Qab QdB Qav4 Qeg.
Open Scope N_scope.
Import QaT QbC Qas Qbl QZ QcA Qfy Qb2.
Import SiteTracker.
Import Qlt Qb7l Qxk Q0d QUi QDA QBY QQF Qb8F Qb8N QCV Qb85 QlP.
Definition Y2W {F}(s:state 64 F)(bs:word 64):=forall h ix,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s h ix ->w2n bs<=w2n(Yq ix).
Definition YkN {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=YdZ s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) /\ named_storage_index_covered s X/\Ys4 s bs/\Y2W s bs.
Lemma Yezh {F}(s t:state 64 F)bs:YrI s t ->Y2W s bs ->Y2W t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0&H&G&Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma Y5N {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj t=Yj s ->YkN s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YkN t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Cov&Sep&Floor);pose proof(YDI s t E)as O.
exact(conj(YJY s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(YezT s t X X O(fun _ _ A=>A)Cov)(conj(YM5 s t bs E Sep)(Yezh s t bs O Floor)))).
Qed.
Theorem Yezi {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YkN s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YdZ t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X t dir packet) ->Ydg s bs tx buf arr msg owns X ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ycd X s t ->YkN t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Initial&Cov&Sep0&Floor0)Done(_&Buf&Prefix&Index&Cover)Nt Nf Keep.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Origin:YrI s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(YG8 s t hp top st q(YaQ s hp st Rst)(YaQ t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(YezT s t X X Origin(fun _ _ A=>A)Cov)(conj _(Yezh s t bs Origin Floor0)))).
apply(YezO s t bs Origin);[|exact(YezP t bs tx msg fence first owns(proj1 Done))|exact Sep0].
destruct(YAr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ YaJ B Member)as(xs&row&ys&Er&Bound&_).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:YaD s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(YeyS s t hp bs row ix W H Rdy Ready(proj2 Bound)Name _ Nf _ _ CW top q P R Select).
- unfold Yl;destruct(Cover hp os fs ws H Bl Tr Warm Gr(bs+n2w 72)%w ltac:(left;unfold YC;rewrite Yo by(pose proof(w2n_lt tx);lia);lia))as(b&len&O&C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End QzW.
Module QAd.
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
Open Scope N_scope.
Import Qad QcA QlP Qat QaT Qab Qb2 QaK Qae QzW QVG Q0d Qcy QoL QeG Qxk QmV Qbh Qa0 Qbl Qau QZ Qaa.
  Definition YjK {F}(s:state 64 F)(bs tx buf arr:word 64):=forall hp old fresh ix,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh -> (forall r,List.In r(old++fresh) ->Ybi s hp r) ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) ->YaD s hp ix ->w2n arr+128<=w2n(Yq ix) /\Yav(YOg bs tx(old++fresh))ix/\ Yav(fun b len=>b=buf/\len=64)ix.
Lemma YN4 {F}(s t:state 64 F)bs tx buf arr:Yj t=Yj s ->YjK s bs tx buf arr ->YjK t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(Yn(Yj t)hp)in H;change(List.Forall2(YaV(Yj t)bs)(block_rows++[YaJ])old)in B;change(List.Forall2(YaV(Yj t)tx)tx_rows fresh)in T;change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yq ix)))in G;change(YaD(Yj t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(Yj s)=memaddrs(Yj t));now rewrite E)).
assert(Be:be s=be t)by(change(be(Yj s)=be(Yj t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(Yj s)=memory(Yj t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yma t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.
Lemma YtE {F}(s:state 64 F)h1 h2 base specs xs ys:List.Forall2(YaV s base)specs xs ->List.Forall2(YaV s base)specs ys -> (forall r,List.In r xs ->Ybi s h1 r) ->(forall r,List.In r ys ->Ybi s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaV s base spec ?peer|-_=>assert(E:r=peer)by(apply(Ya9 s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yl in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Lemma Y6z {F}(s t:state 64 F)base specs xs(len:N):memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) -> (forall a,YC base len a ->memory t a=memory s a) ->List.Forall2(YaV s base)specs xs ->List.Forall2(YaV t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M&G) &W)X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold Yl in*;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold YC;rewrite Yo by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.
Lemma Yezj:forall spec,List.In spec(block_rows++[YaJ]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows YaJ List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yezk:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
  Theorem Yezl {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->YkN u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ydg u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YjK u bs tx buf arr ->YjK v bs tx buf arr.
Proof.
intros D Be Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
  assert(Eix:ix=st).
{ apply(YG8 u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
  destruct(YAr u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
unfold Yn in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as<-.
assert(LCell:forall a,YiJ bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b&n&Xb&C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(YaV v bs)(block_rows++[YaJ])os).
{ refine(Y6z u v bs _ os 80 D _ Yezj _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaV v tx)tx_rows fs).
{ refine(Y6z u v tx _ fs 72 D _ Yezk _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybi v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yma u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(YtE v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(YtE v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End QAd.
Module Qb8O.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb4m QAd QcA Qcy Qau Qbh Qa0 Qbl QaK Qae QcP QbG.
  Theorem Yezm {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:Yerj s bs pl rows n bo arr tx log region buf segments records zones -> (exists hp old fresh,Yn s hp/\List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\Yd6 s hp(YdF(YbC bs pl rows n log bo arr region tx)tx)(old++fresh)) ->YjK s bs tx buf arr.
Proof.
intros Sep(hp&old&fresh&H&B&T&G)hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold Yn in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r&Name&_&S1&Ready&S2&S3&_).
assert(ix=r).
{ apply(Ya9 s hp hp ix r(YaQ s hp ix I')(YaQ s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->Ybi s hp q)by(intros q Iq;exact(YaQ s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(YtE s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(YtE s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qb8O.
Module Qb8P.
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
Open Scope N_scope.
Import Qad QcA Qat QaT Qab Qb2 QaK Qae Q0d Qcy QoL QeG Qbh Qa0 Qbl Qau.
Import Qbi QAd QaQ QBU Qb8O Qb5u Qas Qa8.
  Definition Yezn {F}(s:state 64 F)bs tx buf arr(fence:word 64):Prop:=YjK s bs tx buf arr/\ exists hp ix,Yn s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yq ix)) /\ YaD s hp ix/\ forall b len,YV ix b len ->w2n b+len<=w2n fence.
Definition YDj {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=Y7 s bs tx msg fence first owns/\ YFL s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ Yezn s bs tx buf arr fence.
Lemma Yezo {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:YVe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned&hc&parts&records&zones&Dir&Snap& (Acc&Stor&Apart) &Floors&Bound&Regions& (Reads&Upper)).
split;[now apply YAs|].
split.
- apply YeDU;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os&fs&B&T&G&_).
split;[exact(Yezm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones Stor(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix&Name&_&_&Ready&_).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.
Lemma Yezp {F}(u v:state 64 F)bs tx buf arr msg fence first owns:Y7 u bs tx msg fence first owns ->Yezn u bs tx buf arr fence ->memaddrs v=memaddrs u ->be v=be u -> (forall h,Yn u h ->Yn v h) ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) -> (forall h,Yn u h ->forall a,w2n a+8<=w2n h -> (w2n a+8<=w2n msg+176 \/exists b len,YC b len a/\ forall c k,owns c k ->YU c k b len) ->memory v a=memory u a) ->Yezn v bs tx buf arr fence.
Proof.
intros(hu&os&fs&ws&Hu&Al&Max&BsFit&TxFit&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_) (P&h&st&H&Nx&Rst&Upper)D Be Hp Nt Keep.
assert(h=hu)by(unfold Yn in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:YaD v hu st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 u v hu hu _ _ _(table_lanes st)_ Live(N.le_refl _)W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YC in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(Ya9 v hp' hu ix st(YaQ v hp' ix I')(YaQ v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,YiJ bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Keep;unfold YC in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI u hu _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(YaV v bs)(block_rows++[YaJ])os).
{ refine(Y6z u v bs _ os 80 D _ Yezj _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaV v tx)tx_rows fs).
{ refine(Y6z u v tx _ fs 72 D _ Yezk _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybi v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yma u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(YtE v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(YtE v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
Import QDN.
Lemma Yezq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:Yj t=Yj s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E(T&C&S).
destruct(YeFm s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yezp s t bs tx buf arr msg fence first owns T S).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros h H;change(Yn(Yj t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(Yag true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qb8P.
Module Qb8Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qbs QQ ProtectedGlobal Qae.
Import Qas QsB QxP QaQ QBU.
Theorem Yezr {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yn s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->YFL s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Y7 t bs tx msg fence first owns/\YFL t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp&os&fs&ws&Hp&Al&Max&BsT&TF&FM&MT&TH&_&_&_&_&_&_&_&Bounds).
assert(E:top=hp)by(unfold Yn in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(YGl s t bs tx msg fence first hp hp owns Tables Hp Ptr Al(conj(N.le_refl _)Max)B T D Byte Old).
- apply(Yeab s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia)BsT);try assumption.
*apply Keys;right;right;right;now left.
*apply Keys;right;right;right;right;now left.
Qed.
End Qb8Q.
Module Qb8R.
Import Qb5p QnK Qb5q Qb5i QaE.
Import Parameters.
Import QlE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdE Qzp QJ2 Qnp QrA FrameIterationWork QU QZ QaC Qas Qb2 Qae Qag Qab QN QJ Qaf QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5r Qac Qb5 Qpe QGE QeD Qag QJ2 Qzp QaF FrameIterationWork QaH.
Local Example dispatch_keeps_storage_name:keeps_key(Yag true)YhP Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 Qnp QZ Qb6N QdJ QnO Qaa Qw1 Qb8P QaQ Qb8Q Qb5y.
  Theorem Yezs {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):let G:=YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in let Live:=YhL bs pl rows n bo arr tx log buf address msg fence first lo in let Exit:=Yeu5 bs pl rows n bo arr tx log buf address msg fence first lo in sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Live s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->G s ->Q s ->Ycr s -> (forall x y,memory y=memory x ->Q x ->Q y) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) -> (forall x y,reached driver s Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->YeuC s x y ->~YeuT x ->G x ->Ycr x ->Q x ->Live x ->((G y/\Q y) /\Exit y) /\(Ya y(strlit "go")(n2w 0) \/Ycr y/\Live y)) -> (forall x y(op:word 8),reached driver s Yz x ->eval x Yaq=Some(ValWord(w2w op)) ->~Yfd x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->G x ->Ycr x ->Q x ->Live x ->(G y/\Q y) /\Ycr y/\(~Yetu x ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t/\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(YeuE s t rv lower(fun u=>G u/\Q u)Live Result(YyZ bs pl rows n bo arr tx log buf address msg fence first lo) (Yeu6 bs pl rows n bo arr tx log buf address msg fence first lo) (fun _ L=>or_introl L)M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx&Qx);split;[exact(Yezq x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(Yj y)=memory(Yj x));now rewrite Frame|exact Qx].
- intros x(((hp&os&fs&ws&H&A&Max&_) &_) &_);exists hp;auto.
- intros x y hp At E H Keys Words((Tables&Catalog) &Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h&os&fs&ws&Ptr&A&Max&_).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C&St).
destruct(Yezr x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yezp x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+intros p P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
+exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
- intros x y At Done E Time Origin(((Gx&Qx) &Sx) &Lx).
destruct(classic(YeuT x))as[(Kind&Epi)|Other].
+assert(Frame:forall ep,evaluate(QdE.epilogue_call,x)=(None,ep) ->Yj ep=Yj x).
{ intros ep;destruct Epi as[Clean|(w&Snap&Count)];[exact(YdCY x ep(YJ _ _(proj1 M)_ _ At)Clean)|exact(YdCn x ep w(YJ _ _(proj1 M)_ _ At)Snap Count)]. }
destruct(YeuF x y Done Frame Kind E)as(ep&Same&Exit).
split;[|left;exact(YbMr ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(Yj ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(YyZ bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T&C&St).
destruct(YeuS x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns(path_mapped _ _ _ _ M At)T C Done Frame Kind E)as(T' &C' &Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Me:mapped ep)by(change(mapped(Yj ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)YoT=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(Yap k(fun _=>false)_(YoT,ep)(proj1 Me)Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(Yezp x y bs tx buf arr msg fence first owns T St Dom Byte).
*intros h H;unfold Yn;rewrite K by reflexivity;exact H.
*apply K;reflexivity.
*intros h H a _ _;now rewrite Mem.
+destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy&Ry) &Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy&Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx&Qx) &Sx) &Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ&Sy&Next).
split;[exact(conj GQ Sy)|].
exact(Yeu8 bs pl rows n bo arr tx log buf address msg fence first lo Before After x y(path_mapped _ _ _ _ M At)E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx&Qx) &Sx) &Lx).
exact(YeuB x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After(path_mapped _ _ _ _ M At)Fetch E(proj1 Gx)Sx Lx(fun _ No=>False_rect _(No Priced))).
Qed.
Definition Ysd {F} msg tx(s:state 64 F):Prop:=YbG s msg/\Yb8 s tx.
Lemma Y8B {F} msg tx(x y:state 64 F):memory y=memory x ->Ysd msg tx x ->Ysd msg tx y.
Proof.
unfold Ysd,YbG,Yb8,Yl;intros E;now rewrite E.
Qed.
Lemma Yezt {F}(x y:state 64 F)bs tx msg fence first owns hp:Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Y7 x bs tx msg fence first owns ->Ysd msg tx x ->Ysd msg tx y.
Proof.
intros Hp Keep(h&_&_&_&H&_&_&_&Tx&Fence&Msg&Bound&_)(Warm&Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as<-.
pose proof(w2n_lt hp).
split.
- apply(Yr2 x y msg ltac:(lia));[intros a[_ End];apply Keep;lia|exact Warm].
- apply(Yih x y tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Keep;rewrite Yo by lia;lia.
Qed.
End Qb8R.
Module Q2P.
Import QaQ Qad.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QaG Qai QY Qab QaH QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 QaG Qcc Qcb QaC Qae Q1U.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawW QfQ QbU QbG.
Definition Yezu {F} pl bo(x y:state 64 F):Prop:=forall a,YgA pl bo a ->memory y a=memory x a.
Definition Yezv {F}(sys:state 64 F)lower pl bo:Prop:=forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yezu pl bo s t.
Lemma Yezw {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:Y7 s bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->Yn s hp ->forall a,YgA pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit)Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as<-.
assert(C:forall b len,YbC bs pl rows n log bo arr(builder buf)tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len(or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(Yy4 bs pl rows n log bo arr(builder buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&R& (_&End)).
pose proof(C b len R);lia.
Qed.
Theorem Yezx input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->Yezu pl bo head last ->Yezv sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(YeFj input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)as(x&y&r&Site&E&Back& (tx&log&buf&dir&floor&msg&fence&first&packet&stop&Tables&Cat) &Words).
assert(x=head)by(exact(YXI sys x head(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys)) (reached_trans _ _ _ _ _ _ At Site)Scope));subst x.
rewrite Drive in E;injection E as _<-.
pose proof Tables as(hp&_&_&_&Ptr&_&Top&_).
change(w2n Yy)with scratchStart in Top.
intros a H;pose proof(Yezw head bs pl rows n bo arr tx log buf msg fence first packet stop hp(YAs head bs tx msg fence first _ Tables)Ptr a H).
change(memory(Yj t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Q2P.
Module Qb8S.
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
Import QT QN Qae Qad Qcr QaD QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qpa Qc7 Qch QaS QbI Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG QYJ Qab QaxM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qar Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QfB QaD QaS Qbr Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNQ QaCe Qw4 Qc7 Qcr QkC QfB QtR Qahl.
Import alignment.
Import Qks QaxN Qahl.
Example target_startup_checks:forallb(YaF YvA Y3T)(functions guestAst)=true/\ forallb(YaF YvA writer_family)(functions guestAst)=true/\ forallb(entry_ok Yeu YeIw)(functions guestAst)=true/\keeps_key Yeu YeIw YFi=true/\ excludes_site YcFJ YcFI YFi=true/\check_marks[]YFi=true/\Yg5 YFi=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yezy {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSK,s)=(None,t) ->reached YFi t p u ->YvA p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeIy s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(YnQ YFi t(w2n key+128)Ct _ YvA Obs Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Local Lemma Yezz(p q:prog 64):YvA(Seq p q)=YvA(Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:code e=Yi ->YvA(Seq p Skip)=false ->excludes_site YvA Y3T p=true ->YvA target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Yezz,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 target_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:forallb(fun a=>negb(YvA(Seq a Skip)) &&excludes_site YvA Y3T a&&arena_check YAe a)xs=true ->mapped e ->YZ e ->YvA p=true ->reached(YRV xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YUl e(List.app xs[YSK])))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before YSK YFi e u p(proj1 M)eq_refl eq_refl Mark Path)as(t&Run&R).
destruct(Yezy e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YUl;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(YRV rest)e u p(proj1 M)Off No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAe YJO _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YUl;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf00 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YvA p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y77 start))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRV YeJ0))en p u)in Tail.
destruct(target_action_before YgB _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(target_spine_install YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy6 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y77,YUl;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem Yf01 {F}(start s t:state 64 F)key ret:List.In key YuR ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBF s ->evaluate(YBF,s)=(Some(panSem.Return ret),t) ->forall kb,FLOOKUP(globals(Y77 start))Yeu=Some(ValWord kb) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRc key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRZ _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCI(YcRa key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YvA(Seq(Ymg key 24)(YcRb key))=true)by(unfold YvA;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(Yf00 start u _ M B Chosen Reach)as(kb0&_&_&K0&_&base&H0&Below&_).
rewrite InitKey in K0;injection K0 as<-.
unfold Yn in H;rewrite H in H0;injection H0 as<-.
destruct(YaE(Ymg key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytr u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaK(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|exact Below].
Qed.
Import QaRa QsJ Qag.
Theorem Yf02 {F}(start s:state 64 F)key cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)s ->List.In key YuR ->FLOOKUP(globals s)key=Some(ValWord cell) ->forall kb,FLOOKUP(globals(Y77 start))Yeu=Some(ValWord kb) ->w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(Ycbm start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Yf01 start u v key ret K M Base At Run kb Init)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)), (f_equal(@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb8S.
Module Qb8T.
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
Import Parameters.
Import Qbr Qpa Qx6 QT Qag QYJ Qav Qc7 QaxN Qbp QQ Qaq QJ QaS QaxM Qks QN QG QlJ Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YSC(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input") |_=>false end.
Example input_key_marks:forallb(YaF YSC Y3T)(functions guestAst)=true/\ forallb(YaF YSC writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf03 {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSK,s)=(None,t) ->reached YFi t p u ->YSC p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeIy s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(YnQ YFi t(w2n key+128)Ct _ YSC(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma Yf04 {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YSC Y3T p=true ->YSC target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 input_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma Yf05 {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YSC Y3T a&&arena_check YAe a)xs=true ->mapped e ->YZ e ->YSC p=true ->reached(YRV xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YUl e(List.app xs[YSK])))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf04 YSK YFi e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(Yf03 e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YUl;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf04 a(YRV rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAe YJO _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YUl;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf06 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YSC p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y77 start))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRV YeJ0))en p u)in Tail.
destruct(Yf04 YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(Yf05 YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy6 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y77,YUl;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qb8T.
Module QBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qho QaD QaHE Qb8T QAF QaXM Qb8 Qdb Qcb QbY QZ QT Qag QU QaNG QaV9 QaVG Qbx Qaw QYJ Qan Qaa Qah QafP QaJ Qa7 Qb1u QaVF QaUj Qb1o QaX7 QaxN Qbg Qbp QaHb QaHe QaUo Qd1 QaUt Qcr QaX QbH Qke QaUl QaUk QQ Qac Qai Qef Qb68 QaZ Qaf QaZ6 QaHg QJ QaS QaYp Qks QN QaW7 QaVH QaYq QaW8 QaVo QaVp QaW9 Qgu QG Qae QaHx Qh9 QaA Q8E Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition YNJ {F}(start:state 64 F)(si:word 64):=forall kb,FLOOKUP(globals(Y77 start))Yeu=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yga d ->evaluate(Yga,d)=(None,c) ->reached YnX c p u ->Yea p=true ->exists si pl fin key b,YNJ start si/\reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwH(memory b)pl/\Yci2 b pl fin/\YZ b/\Yb6 b Yc1 Yc0 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciL input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(Ycgm input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(YciS c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yai _ _ Post YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ycgp h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(Ycgn _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3n input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
destruct(Ych5 start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc3Z input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(Ycii _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(Yf06 start d Yga M Base eq_refl At)as(k0&_&_&K&_&lim&Hlim&Fits).
rewrite Kb in K;injection K as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Ycgr h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwJ input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwK(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yo by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yci3 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaI in*;rewrite Gb;exact AtArena|split;[unfold Yb6 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFN start d Yga M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Yga,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yai _ _(proj1 mpt_scratch_checks)YnX c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(YchI input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(YchI input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
Qed.
Local Lemma initialized_setup_key_workspace input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists si pl(fin bs:word 64),YNJ start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaK(w2n fin)(globals u) /\YcwH(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(Yckn b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YrB v(w2n fin)Yc1 Yc0 out)by(unfold YrB;change(YrB b(w2n fin)Yc1 Yc0 out);unfold YrB;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Yckp v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YclR h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
destruct(YclS db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YcwN z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YcwK(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yo by lia;lia.
Qed.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeW _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Ym5 _ _ _ _ _ _ _ U Frame(YJ _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem Yf07 input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny s ->Ya s(strlit "si")si ->YNJ start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yzy t ->Ya t(strlit "si")si ->YNJ start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeW _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YJ _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y49)YoD s Yzy t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavI,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y49(YkZ "execute_block")YavH Yzy)by(exact(proj2(proj2 U))).
rewrite(Ym5 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(YavF _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeW _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YIV,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(Yf07 input ctxt s0 k v si D At S).
Qed.
Theorem Yf08 input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\YNJ start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi8 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yehn input ctxt s0 k en lower D U P ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0075.Qb1u.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeW _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(w& ->);destruct(YMK en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate Yi guestAst.
Theorem Yf09 input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\YNJ start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeW _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YL1 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(Yf08 input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QBe.
Module Qb8U.
Import QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf Qae QJ Qab QN QG QQ Qah Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import QsJ QaRa QtR Qc4 QYJ QaxN QaxM QaiL Qeq QlG QAL Qayv Qayw Qb8S QBe Qgu Qaw.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yf0A {F}(head:state 64 F)(a:word 64):= (forall ws,FLOOKUP(globals head)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a) /\ (forall kb,FLOOKUP(globals head)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n a).
Local Definition Yf0B(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx") |_=>false end.
Local Example fresh_observed:Ydsf Yf0B=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf0C input ctxt s0 k sys p head a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys p head -> (Yf0A head a<->Yif start a/\YNJ start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&_&_&Init&Ksys&_).
destruct(Ydsh start sys Yf0B Qc4.fresh_tx_call M Base(YHh _ _ D)fresh_observed eq_refl Fresh)as(ws&Hp&Wsys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
pose proof(YJ _ _(proj1 M)_ _ Sys)as C.
assert(Key:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)Yib=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _ C(eq_refl:keeps_key Yib YL0 body=true)Path));exact Wsys. }
split;intros(W&K);split;intros x X.
- unfold Yn in Hp,X;rewrite Hp in X;injection X as<-;exact(W _ Work).
- rewrite Init in X;injection X as<-;exact(K _ Key).
- rewrite Work in X;injection X as<-;exact(W _ Hp).
- rewrite Key in X;injection X as<-;exact(K _ Init).
Qed.
Theorem Yf0D input ctxt s0 k sys p head key cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys p head ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->Yf0A head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
apply(proj2(Yf0C input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(Yf02 start sys key cell M Base Site K Bind)].
destruct(Ycbm start sys(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(YdZC start u v key ret K M Base(YHh _ _ D)At Run)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y4Z in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)), (f_equal(@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb8U.
Module Qb8V.
Import Qb8U Qat QaQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qab QaH QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaC Qae.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawW QfQ QbU QbG QcY Qan Q2P.
  Definition Yf0E {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=YgA pl bo a \/ (w2n a+16<=w2n pl/\w2n a+8<=w2n bs/\w2n YG<=w2n a/\ Yf0A head a/\ forall nib,FLOOKUP(globals head)YaG=Some(ValWord nib) ->w2n nib+64<=w2n a).
Lemma Yf0F {F}(head:state 64 F)bs pl rows n log bo arr region tx a:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->Yf0E head bs pl bo a ->exists b len,YbC bs pl rows n log bo arr region tx b len/\YC b len a.
Proof.
intros P B[E|(_&End&Low&_)].
- exact(Yy4 bs pl rows n log bo arr region tx a P B E).
- exists(n2w 88:word 64),(w2n bs+80-88);split.
+right;right;right;right;right;split;reflexivity.
+unfold YC;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
Lemma Yf0G {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:Y7 s bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->Yn s hp ->forall a,Yf0E head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a[E|[L _]].
- exact(Yezw s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End Qb8V.
Module Qb8W.
Import QaQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qab QaH QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaC Qae.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawW QfQ QbU Qb8R Q2P Qb8V.
Definition driver_orders {F} bs pl bo msg tx(head s:state 64 F):Prop:=Ysd msg tx s/\ forall a,Yf0E head bs pl bo a ->memory s a=memory head a.
Lemma Yf0H {F} bs pl bo msg tx(head x y:state 64 F):memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E(Q&K);split;[exact(Y8B msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma Yf0I {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:let owns:=Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Y7 x bs tx msg fence first owns ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G(Q&K);split;[exact(Yezt x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a(Yf0G head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qb8W.
Module Qb8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf Qag QbY Qab Qbh Qau Qfw Qa0 Qa8 Qat.
Import alignment.
Import QbC Qdi QaC.
Import Qsz QoL QHl QmE QaK Qbi Qgm Qb9 Qg7 ProtectedGlobal Qag.
Definition delete_family:=YdB(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qpt QaQ Qsj.
Theorem Yf0J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop): (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaV s(owner_record o bs tx msg)row r ->Ybi s hp r ->YYY t hp(Yq r)(Yau r)(table_stride r)(table_arrays_at r)) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yq r))by(congruence).
pose proof(YwH s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YYY t hp(Yq r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXt s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(Yma s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd3V s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YoL s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
Theorem Yf0K {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop): (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaV s(owner_record o bs tx msg)row r ->Ybi s hp r ->YDw s r) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(Yf0J s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_&Field) &_);rewrite Slot in Field;injection Field as Addr.
assert(Arg:Ya s(strlit "t")(Yq r))by(congruence).
exact(proj1(Yd4W s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qb8X.
Module Qb8Y.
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
Import Qas Qau Qbh Qa0 QdB Qat Qfw QaK QaT QmE QHl QUn Qa8 QU QN QT QJ QZ QaP.
Local Opaque evaluate Yi.
Theorem Yf0L {F}(s t:state 64 F)hp tx old fresh owns r spec ret:Ydd s hp owns(old++fresh) ->List.NoDup(map Yq(old++fresh)) ->List.Forall2(YaV s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->YaV s tx spec r ->~List.In(record_offset spec)[8;24;40;56] -> (forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq q)) ->YaD s hp q) ->owns tx 72 ->w2n tx+72<=dimword 64 ->code s=Yi ->Ya s(strlit "t")(Yq r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yl t tx i=Word(Yq q)) ->YaD t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(YwH s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i[8;24;40;56] ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply Writes;apply(Yd3U r tx 72).
- intros b len d size[-> ->]Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold YC;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq q)).
{ destruct Case as[I|(i&I&Slot)];[now left|right;exists i;rewrite<-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:Yq r<>Yq q).
{ intros Eq;destruct Pre as[I|(i&I&Slot)].
- apply(NoDup_app_disj(map Yq old)(map Yq fresh)ND(Yq q));[now apply in_map|rewrite<-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite<-(Ye7M s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_&At) &_).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(Ye7N(Ye7L s tx)(map record_offset tx_rows)_ _ Fnd(in_map _ _ _ Spec)L).
unfold Ye7L;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base&Width&Wide&Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yf8 s t hp hp _ _ _(table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(Yd3U r b n a);[|exact Cell].
intros d sz p m[-> ->]Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End Qb8Y.
Module Qb8Z.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QU QkK Qel Qpt QmE QaK Qb2 Ql5 QdB Qo0 QmV Qa8 Qae Qat Qau QQ QN QT QJ ProtectedGlobal Qag.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example delete_catalog_keys_checked:forallb delete_keeps[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf0M {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:mapped s ->YcW s hp dir segments records zones ->Y7s s hp dir segments records zones ceiling ->YuV segments records zones r ->List.In r members ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->Yav(YOg bs tx members)index ->Ybi s hp r ->Ya s(strlit "t")(Yq r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YcW t hp dir segments records zones/\YaD t hp index/\ FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq index)) /\ Y7s t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(YwH s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed&Body);exact(Yap _ _ Closed(_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P&N&Floor&Bounds&Table&Cat).
assert(Ptr:Yn t hp).
{ unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,YeK s hp dir segments records zones p n ->forall a,YC p n a ->memory t a=memory s a).
{ intros p n Piece a[Lo Hi];apply Writes;intros(b&len&Seg&L&U).
destruct(Sep b len Seg)as(Cov&Ra&Za).
pose proof(YCT s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold YU in*;lia. }
assert(Ix:YaD t hp index).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece[Lo Hi];apply Writes;intros(b&len&Seg&Lw&Up).
assert(B:YOg bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold YU in*;lia. }
assert(K:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;right;now left).
split.
- exact(Yp8 s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(YeDS s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End Qb8Z.
Module Qb8a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsz QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ QaP QaK Qa8 Qau Qat Qsz.
Import alignment.
Import Q8y QaZp Qqm Qsz QcN QnA QmE QHl Qi4 QJe Qil.
  Lemma Yf0N:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf0O {F}(P:state 64 F->Prop): (forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->forall s t,P s ->evaluate(YU1,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Ps E;change(evaluate(While YO9 truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s YO9)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as<-;exact Ps];destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s))as[[o|]u]eqn:B.
- pose proof(Ytb truncate_body Yf0N _ _ _ B)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u Ps B)E).
Qed.
Theorem Yf0P {F}(s t:state 64 F)hp r ret:mapped s ->Ya s(strlit "t")(Yq r) ->YaS s hp r ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->YaS t hp r/\YvZ(YE3 r)(memory s)(memory t) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,Yh guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq YU1(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh&e&q&Sh);rewrite Sh in Run.
destruct(YdM0 _ _ _ _ _ _ _ Run ltac:(discriminate))as(val&u&_&_&Body& ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(YM6 _ _ _ _ _ Body)as[Loop|(m&Loop&Ret)].
{ exfalso;change(evaluate(While YO9 truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(Yb9c _ _(Ytb truncate_body Yf0N)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y/\Ya y(strlit "t")(Yq r) /\YaS y hp r/\ YvZ(YE3 r)(memory s)(memory y) /\memaddrs y=memaddrs s/\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(Yij s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My&Ty&Ry&Wy&Dy&By)B.
assert(Rd:YaS(dec_clock y)hp r)by(apply(YiL y _ hp r);[unfold Yj,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(Yd4f(dec_clock y)z hp r My Ty Rd B)as(Loc&Rz).
destruct(YaXx(dec_clock y)z(proj1 My)B)as(_&ret' & (args&ls&sh' &en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(YiL _ en hp r At Rd)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(YwH en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz&_&Bz&_).
split;[exact(YI _ _ _ _ B My)|split;[unfold Ya;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal(@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal(@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(Yf0O P Step s1 m P1 Loop)as(_&_&Rm&Wm&Dm&Bm).
destruct(Ydh0 _ _ _ _ Ret)as(Mu&_).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du&_&Bu&_).
split;[|split;[|split]].
- apply(Yij m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.
  Theorem Yf0Q {F}(s t:state 64 F)hp owns prefix r suffix ret:let members:=prefix++r::suffix in mapped s ->Ya s(strlit "t")(Yq r) ->YaS s hp r ->Ydd s hp owns members ->List.NoDup(map Yq members) ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->Ydd t hp owns members/\YaS t hp r/\memaddrs t=memaddrs s/\be t=be s/\ forall b n a,owns b n ->YC b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(Yf0P s t hp r ret M T Row Run)as(Rt&W&D&B).
pose proof Rt as((_&_&_&Rep) &_).
destruct(Yd3V s t hp owns prefix r suffix Group Unique D B W Rep)as(G&Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End Qb8a.
Module Qb8b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ QaP QaK Qa8 Qau Qat QZ.
Import alignment.
Import Q8y QaZp Qqm Qb8a QcN Qfk Q9P Qil QaA QDN QnA QmE QZ Qta QU Qag QwB.
  Lemma Yf0R {F}(s u:state 64 F)child ti ni tab:code s=Yi ->Ya s(strlit "child")child ->Yl s child ti=panSem.Word tab ->evaluate(YWp ti ni,s)=(None,u) ->exists en z v,Ya en(strlit "t")tab/\Yj en=Yj s/\ evaluate(Yh guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold YWp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(YlD ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(YlD ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as<-.
assert(Ev:table_value=ValWord tab).
{ change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w ti)))=Some table_value)in Tv;cbn[eval]in Tv;rewrite(Ybg s _ _(n2w ti)Child)in Tv.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Tv;destruct(classical_dec _)in Tv;try discriminate Tv.
unfold Yl in T;rewrite T in Tv;injection Tv as<-;reflexivity. }
subst table_value.
assert(Fn:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(clock s=?0)eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
lazymatch type of E with context[evaluate(?p,entry)]=>destruct(evaluate(p,entry))as[[r|]z]eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct(negb _)in E;try discriminate E;injection E as<-.
exists entry,z,v;split;[reflexivity|split;[reflexivity|split;[exact B|reflexivity]]].
Qed.
Theorem Yf0S {F}(e t:state 64 F)child ret hp owns members rA rK:mapped e ->Ya e(strlit "child")child ->Ydd e hp owns members ->List.NoDup(map Yq members) ->List.In rA members ->List.In rK members ->Yq rA<>Yq rK ->YaS e hp rA ->YaS e hp rK ->Yl e child 168=panSem.Word(Yq rA) ->Yl e child 176=panSem.Word(Yq rK) -> ~YE3 rA(child+n2w 176)%w ->evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->Ydd t hp owns members/\YaS t hp rA/\YaS t hp rK/\ memaddrs t=memaddrs e/\be t=be e/\ (forall b n a,owns b n ->YC b n a ->memory t a=memory e a) /\ (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yap k Yett Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(YM6 _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbM _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0R e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yj en1));rewrite Fr1;exact M).
assert(RA1:YaS en1 hp rA)by exact(YiL e en1 hp rA Fr1 RA).
assert(RK1:YaS en1 hp rK)by exact(YiL e en1 hp rK Fr1 RK).
assert(G1:Ydd en1 hp owns members)by exact(YUL e en1 hp owns members Fr1 G).
destruct(Yf0P en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&_&_).
destruct(in_split _ _ IA)as(pa&sa&EA).
rewrite EA in G1,U.
destruct(Yf0Q en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1&RAz&Dz1&Bz1&Kz1).
rewrite<-EA in Gz1,U.
pose proof(Yd5l en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yj en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yl u child 176=panSem.Word(Yq rK)).
{ unfold Yl in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yq rK)).
rewrite(W1 _ Keep176);change(memory(Yj en1)(child+n2w 176)%w=panSem.Word(Yq rK));rewrite Fr1;exact SK. }
destruct(YM6 _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbM _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0R u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite Fr2;exact(YI _ _ _ _ Run1 M1)).
assert(Fu:Yj u=Yj z1)by reflexivity.
assert(RK2:YaS en2 hp rK)by exact(YiL u en2 hp rK Fr2(YiL z1 u hp rK Fu RKz)).
assert(RA2:YaS en2 hp rA)by exact(YiL u en2 hp rA Fr2(YiL z1 u hp rA Fu RAz)).
assert(G2:Ydd en2 hp owns members)by exact(YUL u en2 hp owns members Fr2(YUL z1 u hp owns members Fu Gz1)).
destruct(Yf0P en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
destruct(in_split _ _ IK)as(pk&sk&EK).
rewrite EK in G2,U.
destruct(Yf0Q en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2&RKz2&Dz2&Bz2&Kz2).
rewrite<-EK in Gz2,U.
pose proof(Yd5l en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yj t=Yj w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
assert(Fw:Yj w=Yj z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(YUL z2 t hp owns members Ft Gz2)|].
split;[exact(YiL z2 t hp rA Ft RAz2)|].
split;[exact(YiL z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(Yj en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(Yj en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
    Theorem Yf0T {F}(e t:state 64 F)child ret hp owns members rA rK:mapped e ->Ya e(strlit "child")child ->Ydd e hp owns members ->List.In rA members ->List.In rK members ->Yq rA<>Yq rK ->YaS e hp rA ->YaS e hp rK ->Yl e child 168=panSem.Word(Yq rA) ->Yl e child 176=panSem.Word(Yq rK) -> ~YE3 rA(child+n2w 176)%w ->evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->YvZ(fun a=>YE3 rA a \/YE3 rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(YM6 _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbM _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0R e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yj en1));rewrite Fr1;exact M).
assert(RA1:YaS en1 hp rA)by exact(YiL e en1 hp rA Fr1 RA).
assert(RK1:YaS en1 hp rK)by exact(YiL e en1 hp rK Fr1 RK).
destruct(Yf0P en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&Dz1&Bz1).
pose proof(Yd5l en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Fu:Yj u=Yj z1)by reflexivity.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yj en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yl u child 176=panSem.Word(Yq rK)).
{ unfold Yl in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yq rK)).
rewrite(W1 _ Keep176);change(memory(Yj en1)(child+n2w 176)%w=panSem.Word(Yq rK));rewrite Fr1;exact SK. }
destruct(YM6 _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbM _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0R u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite Fr2;exact(YI _ _ _ _ Run1 M1)).
assert(RK2:YaS en2 hp rK)by exact(YiL u en2 hp rK Fr2(YiL z1 u hp rK Fu RKz)).
destruct(Yf0P en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yj t=Yj w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
intros a Na.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(Yj en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(Yj en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End Qb8b.
Module Qnl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QT QaQ QoL Qpz Qbh Qa0 QnJ Qaa QZ QaK Qau Qa8 QaT Qae Qad QjC.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YQ5 {F}(s:state 64 F)hp r c k:Ybi s hp r ->YV r c k ->w2n c+k<=w2n hp.
Proof.
intros(_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_))Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIm,Ytg in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Qau.table_stride in*;lia.
Qed.
Lemma Yf0U {F}(s t:state 64 F)hp owns rows:Ydd s hp owns rows ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydd t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready&Apart);split;[|exact Apart].
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo&Hi);apply Keep;pose proof(YQ5 s hp r b n Ready Seg);lia.
Qed.
Lemma Yf0V {F}(s t:state 64 F)(base:word 64)rows items(bound:N): (forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->List.Forall2(YaV s base)rows items ->List.Forall2(YaV t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D&V) &Sz&St)Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+rewrite Yo by(pose proof(Off row(or_introl eq_refl));lia);lia.
+rewrite Yo by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.
Theorem Yje {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(rewrite YGb,YeUX;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yn;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf0U s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf0V s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf0V s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf0V s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.
  End Qnl.
Module Qb8c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ Qaa QaP QaK Qa8 Qau Qat.
Import alignment.
Import Q8y QaZp Qqm QmE Qau Qat Qas QaP Qaa Qa8 QaT QNf Qnl Qao Qad.
Import Parameters.
  Lemma Yf0W {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs: (forall b n,small b n ->big b n) ->Ydd s hp big rs ->Ydd s hp small rs.
Proof.
intros Sub(Each&Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd&Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.
Lemma Yf0X(m m':Yxn)rA rK q:YvZ(fun a=>YE3 rA a \/YE3 rK a)m m' ->Yav(YV rA)q ->Yav(YV rK)q ->forall b len cell,YV q b len ->YC b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c&k&Sa&Ca)|(c&k&Sk&Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold YU,YC in*;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold YU,YC in*;lia.
Qed.
Lemma Yf0Y(l:list table_instance)x y:List.NoDup(map Yq l) ->List.In x l ->List.In y l ->Yq x=Yq y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite<-E;apply in_map;exact Ix.
Qed.
Lemma Yf0Z(pre:list table_instance)a b:List.NoDup(map Yq(pre++[a;b])) ->Yq a<>Yq b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.
Lemma Yf0a(l1 l2:list table_instance)x y:List.NoDup(map Yq(l1++l2)) ->List.In x l1 ->List.In y l2 ->Yq x<>Yq y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.
  Lemma Yf0b {F}(s:state 64 F)hp r child:YH child ->Ybi s hp r ->w2n hp<=w2n Yy ->~YE3 r(child+n2w 176)%w.
Proof.
intros(Lo&Hi&_)Rd Lim(c&k&Sg&C1&C2).
pose proof(YQ5 s hp r c k Rd Sg)as Below.
pose proof YeTL as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite Yo in C1,C2 by exact Fit.
unfold scratchStart in*;lia.
Qed.
    End Qb8c.
Module Qb8d.
Import Qb8W Qb8V Qcl Qb0 QcA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ.
Import asm.
Import QQ Qbu Qae Qaa QaK Qa8 Qau Qat QZ.
Import alignment.
Import Qb8b QST QbC Qdi QkJ QeG QaQ Qau Qat Qbh QaC Qas QcP QbG Qbl Qa0 Qbu Qaa Qa8 QZ QaT Qao.
Import Parameters.
Import Qb0 Qcl.
  Import Qb8P QAd Qb8c QIN QnO QkK Qo0 Qel Qb2 Qcy Qa2.
  Theorem Yf0c {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YbG s msg ->Yky s msg 152 ->Yky s msg 160 ->Ybh s child msg ->YH child ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ YbG t msg/\Yky t msg 152/\Yky t msg 160/\ (forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT&WC&Prot&h&st&H&Nx&Rst&Upper)HO L152 L160(A168&A176)Fr Run.
assert(C168:Yl s child 168=Yl s msg 152)by(rewrite !Ybt,A168;reflexivity).
assert(C176:Yl s child 176=Yl s msg 160)by(rewrite !Ybt,A176;reflexivity).
pose proof RT as(hp&old&fresh&warm&Hp&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&Bo&Bf&Bw&G&U&OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in*.
assert(Layout:Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf0W s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yq wA<>Yq wK)by exact(Yf0Z _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.
destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf0Y members);[exact U| |exact IA|].
- exact(Yebs s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf0Y members);[exact U| |exact IK|].
- exact(Yebs s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yl s child 168=Word(Yq wA))by(rewrite C168;exact S1).
assert(SK:Yl s child 176=Word(Yq wK))by(rewrite C176;exact S2).
pose proof(Yf0b s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf0S s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf0T s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yn t hp)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yn t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yn in*;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold YC;rewrite Yo by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->Yl s base off=v ->Yl t base off=v).
{ intros base off len v O Fit Le S;unfold Yl in*;rewrite(Keep base len _ O);[exact S|unfold YC;rewrite Yo by lia;lia]. }
assert(Fbs:YoL s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:YoL s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:YoL s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YC in*;lia]. }
assert(Bot:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaV t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:Y7 t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->Yq q<>Yq wA ->Yq q<>Yq wK ->forall b len cell,YV q b len ->YC b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(Yf0X _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A&K);unfold Y8 in A,K;unfold Yl in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(Yq wA))in A.
change(w2n(Yq wA)+88<=w2n(Yq wK))in K.
intros a End;apply W;intros[(b&len&Seg&C)|(b&len&Seg&C)];unfold YC in C.
- pose proof(YnV s hp wA b len(proj1 T1)Seg);lia.
- pose proof(YnV s hp wK b len(proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_rollback_child_access)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
assert(Preserve:forall ix,YaD s hp ix -> (forall b len,YV ix b len ->w2n b+len<=w2n fence) ->YaD t hp ix).
{ intros ix(Base&Wd&Wide&Live)Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes ix)_ Live(N.le_refl _)Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold YC in C;apply Early;lia. }
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:YjK t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybi t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).
assert(Eo:old'=old).
{ refine(eq_sym(YtE t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YtE t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->Yl s msg off=v ->Yl t msg off=v).
{ intros off v Le S;unfold Yl in*;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold YbG,Y8 in*;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc&segments&records&zones&oldc&freshc&index&Hc&Dir&Boc&Bfc&Grc&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(Eh:hc=hp)by(unfold Yn in*;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(Ywq s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(Ywq s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,YeK s hp dir segments records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Piece a[L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(Yp8 s t hp hp dir segments segments records zones Dir M Dt Bt Hpt(N.le_refl _)(or_introl eq_refl)(Names _(or_introl eq_refl))Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _(or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(YeDS s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:Ydd t hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl t tx i=Word(Yq r)) ->YaD t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct C as[O|(i&Ii&Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold Yl in*;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold YC;rewrite Yo by lia;lia]. }
pose proof(Strong r I Cs)as(Base&Width0&Wide&Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:Yq r<>Yq wA)by exact(Yf0a _ _ r wA U I(or_introl eq_refl)).
assert(NK:Yq r<>Yq wK)by exact(Yf0a _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.
Import QdJ Qw1.
Corollary Yf0d {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->Yky s msg 152 ->Yky s msg 160 ->Ybh s child msg ->YH child ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ driver_orders bs pl bo msg tx head t/\Yky t msg 152/\Yky t msg 160.
Proof.
intros M Ch Cover Inv((Warm&Fields) &Old)AA AK Links Fr Run.
destruct(Yf0c s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Ch Cover Inv Warm AA AK Links Fr Run)as(Post&WarmT&At&Kt&Early&Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h&_&_&_&_&_&_&_&Tx&FM&_&_&_&_&_&_&_&_&_&Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(Yih s t tx Fields)].
intros spec I;pose proof(YDe spec I);unfold Yl;apply Early;rewrite Yo by lia;lia.
- intros a E.
assert(C:forall b len,YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(Yf0F head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)E)as(b&len&R&Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End Qb8d.
Module Qb8e.
Import Qb8W Qcl Qb0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8P Qb8d Qao Qjm Qb0 QDY Qcl QH5 QuO QQ QkJ QaC Qas Qae QZ Qab.
Import QcN.
Lemma Yf0e {F}(s t:state 64 F)msg off:Yj t=Yj s ->Yky s msg off ->Yky t msg off.
Proof.
intros E Link hp H;change(Yn(Yj t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r&Slot&Row);exists r;split;[|exact(YiL s t hp r E Row)].
unfold Yl;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.
Theorem Yf0f {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->Yfs s bound child account storage ->Ybh s child msg ->YH child ->evaluate(Yiw,s)=(None,t) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ driver_orders bs pl bo msg tx head t/\Yky t msg 152/\Yky t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YV8 s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:Yky s msg 152).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybt|exact A]. }
assert(AK:Yky s msg 160).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybt|exact K]. }
destruct(Yf0d head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover(Yezq s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv) (Yf0H bs pl bo msg tx head s en eq_refl Orders) (Yf0e s en msg 152 eq_refl AA)(Yf0e s en msg 160 eq_refl AK)Links Fr Body)as(Post&Q&AA' &AK').
set(u:=set_locals(locals s)last).
split;[exact(Yezq last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(Yf0H bs pl bo msg tx head last u eq_refl Q)|exact(conj(Yf0e last u msg 152 eq_refl AA')(Yf0e last u msg 160 eq_refl AK'))].
Qed.
End Qb8e.
Module QzT.
Import Qb8W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8P Qao QQ QaC Qas Qae Qab.
Import Qb8Q QsB Qb2 Qaa QC5 QaG QbU.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition Ybz(s:state 64 F):=YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s/\ driver_orders bs pl bo msg tx head s.
Lemma Yv2(s t:state 64 F):mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ybz s ->Ybz t.
Proof.
intros M D B Keys St Words((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(Yezr s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns M D B Keys H Low(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yf0I head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Yezp s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as<-;exact(Low a L).
Qed.
Lemma Yf0g(s t:state 64 F)parent r:mapped s ->YF s parent ->YH parent ->evaluate(YoR,s)=(r,t) ->Ybz s ->Ybz t.
Proof.
intros M Act(Low&High&_)Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yv2 s t M D B(fun k _=>Y95 s t r k(proj1 M)Run) (Y95 s t r _(proj1 M)Run));[|exact Inv].
intros a Bound;apply(YNF s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in*.
rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Accounting.
End QzT.
Module Qb8f.
Import Qb8V.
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
Import Qaa QN QT QU QQ Qae Qbl QaT QZ Qbh Qau Qa0 Qa8 Qat QcP QbG QbC QaC QbU Qsz QoL QHl QmE QaK Qgm Qg7 Qas QST Qb8X Qb8Y Qb8Z Qsj Qb2 QcA QAd QnO Qcy Qa2 QcN QzT QdJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yf0h {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yq row=tab/\YaS s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M((Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper) & (Warm0&Fields) &Old)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaV s tx spec r ->Ybi s hp r ->YDw s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya9 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf0K s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Ywq s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Ywq s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybq s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yq r))by(congruence).
destruct(Yf0M s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYY t hp(Yq r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd4W s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yma s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydd t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd3V s t hp reg(old++pre)r post Group Unique Dom Byte(YwH s t r hp ret Live(proj1 M)ArgR Run)New)). }
pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(Y6z s t bs _ old 80 Dom ltac:(lia)Yezj);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(Y6z s t tx _ fresh 72 Dom ltac:(lia)Yezk);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yn in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaD t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(YwH s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YC in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st))).
{ rewrite(YbN(Yag true)_(YbK _ 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:YjK t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybi t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).
assert(Eo:old'=old).
{ refine(eq_sym(YtE t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YtE t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }
split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf0L s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+split.
*apply(Yr2 s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YC in*;lia].
*apply(Yih s t tx Fields).
intros q J;pose proof(Yezk q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YC;rewrite Yo by lia;lia.
+intros x E.
assert(C:forall b len,YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0F head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Lemma YYw off:List.In off[16;32;48;64] ->exists spec,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End Qb8f.
Module Qb8g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat Qae QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QB7 Qng QmE.
Import SourceSemantics.
Import QN QQ QZ Qae.
Local Opaque evaluate Yi.
Import QaQ Qcy QbC QcN Qb8f QjN Qab.
  Lemma Yf0i {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:Y7 en bs tx msg fence first owns ->owns b len ->mapped en ->Yn en hp ->Yq r=tab ->YaS en hp r -> ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/ (forall c k,YV r c k ->YU b len c k)) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->forall a,YC b len a ->memory fin a=memory en a.
Proof.
intros(h&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)O M P Addr(Ready&_)Hit T K Run a A.
unfold Yn in H,P;rewrite P in H;injection H as<-.
assert(Clear:forall c k,YV r c k ->YU b len c k).
{ destruct Hit as[(off&Ioff&Slot)|Cl];[|exact Cl].
destruct(YYw off Ioff)as(spec&Tin&Mut&Eq);subst off.
destruct(Ybq en tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R&Apart).
assert(item=r)by(apply(Ya9 en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- apply(YwH en fin r hp rv Ready(proj1 M)T Del).
intros(c&k&HitSeg&W);pose proof(Clear c k HitSeg);unfold YC,YU in*;lia.
- apply(YIf en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L&N&E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(YfK(fun b' len'=>b'=b/\len'=len)r));[|auto].
intros b' len' c k[-> ->];exact(Clear c k).
Qed.
Import Qw9 Qaz6.
Definition Yf0j {F}(x:state 64 F)tx log b len:=forall e w en snap count hp r v,Yj e=Yj x ->Ya e(strlit "snap")snap ->eval(set_locals(locals e)x)YeY3=Some(ValWord snap) ->witer Qng.journal_guard journal_body e w ->eval w Qng.journal_guard=Some(ValWord v) ->v<>n2w 0 ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Yl w(YhD log(count-n2w 1)%w)0=Word(Yq r) ->Yn en hp ->YaS en hp r ->Yau r=32 -> ~(exists off,List.In off[16;32;48;64] /\Yl en tx off=Word(Yq r)) ->forall c k,YV r c k ->YU b len c k.
Definition Yf0k {F}(x y:state 64 F)bs tx msg fence first log:=forall owns,Y7 x bs tx msg fence first owns ->forall b len,owns b len ->Yf0j x tx log b len ->forall a,YC b len a ->memory y a=memory x a.
Lemma Yf0l {F}(x y z:state 64 F)bs tx msg fence first log:Yj z=Yj y ->Yf0k x y bs tx msg fence first log ->Yf0k x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.
Lemma Yf0m {F}(x y:state 64 F)bs tx msg fence first log:Yj y=Yj x ->Yf0k x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qb8g.
Module QVT.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QJ QaK Qae.
Open Scope N_scope.
Import Qbh Qbl Qa0 Qa8 QaT.
Import QaQ QaK Qau Qae.
  Theorem Yf0n {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall hp old fresh warm,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->Yav X r) -> (forall b len,X b len ->88<=w2n b/\24<=len/\forall hp,Yn s hp ->w2n b+len<=w2n hp) ->Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds)Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L&S&E);exact(conj L(conj S(E h H)))].
Qed.
End QVT.
Module Qb3.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QeG Qab Qae Qad.
Open Scope N_scope.
Import QaQ Qae QVT Qqv Qnl.
Definition Ycb {F}(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.
Lemma Ya4 {F}(x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->Ycb x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yje x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.
Lemma YiT {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first X ->Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
apply(Yf0n s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(YhY s hp h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(YhY s hp h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(YhY s hp h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L&K&E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact E.
Qed.
Import Q3o Qng.
Lemma Yfc {F}(x y z:state 64 F)bs tx msg fence first:Ycb x y bs tx msg fence first ->Ycb y z bs tx msg fence first ->Ycb x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.
Lemma Yf0o {F}(x y:state 64 F)bs tx msg fence first(count:word 64):Yj y=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->Ycb x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yje x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.
Lemma Y1P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:Yg0 s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yn t stop ->aligned 3 stop ->w2n h<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiJ bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->Ycb s t bs tx msg fence first.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_)P Al Span BG TG D B LK owns R.
refine(Yewi s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(YhY s h h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(YhY s h h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(YhY s h h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qb3.
Module QXD.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaC QtM QoK QaK Qaj3 Qat Qau QrE Qae QcN.
Import QZ QT QU QQ Qg7 QaT Qad.
Open Scope N_scope.
Import Qg9 QJw Qa8 QoK QrE.
Definition YKg(hp:word 64)r key:=let a:=table_arrays_at r in YpV(Yq r)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key(Yau r).
Lemma Yf0p hp stop r key:YKg hp r key ->w2n hp<=w2n stop ->YKg stop r key.
Proof.
intros(Foot&End&Apart)Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma Yf0q {F}(t:state 64 F)stop r keys nodes order key:let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in YpV(Yq r)keys(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key(Yau r) ->w2n keys<=w2n stop ->YaS t stop q ->YKg stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yau r<=w2n stop);lia|].
exact(YblW t(Yq q)keys nodes order pos(Yau q)(table_stride q)(Yc5(table_arrays_at q))key Lay Foot End).
Qed.
Theorem Yf0r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YKg hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YKg stop target key/\Yq target=Yq r/\ Yau target=Yau r/\YaS t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(YdaR s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(fun stop target=>YKg stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(Yf0p hp);assumption.
- destruct(YeIc s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns&ord&stop&Next&Al&Grown)];[now left|].
destruct(YpY s t hp ret Map Ptr Align Limit Run)as(_&top&H&_&Span).
unfold Yn in H,Next;rewrite Next in H;injection H as<-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(Yf0q t stop r hp ns ord key Q(proj1 Span)Grown)))).
Qed.
End QXD.
Module QYl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qhk Qau Qat Qae Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QaC Qcy.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG Qqv QcN QMq Qb4j.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yq r=dst/\YaS s hp r/\YZV hp r key.
Lemma Yf0s {F}(s:state 64 F)dst key hp r:undo_key s dst key ->Yn s hp ->Yq r=dst ->Ybi s hp r ->YaS s hp r/\YZV hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya9 s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Import QXD.
Definition Yf0t {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yq r=dst/\YaS s hp r/\YKg hp r key.
Lemma Yf0u {F}(s:state 64 F)dst key hp r:Yf0t s dst key ->Yn s hp ->Yq r=dst ->Ybi s hp r ->YaS s hp r/\YKg hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya9 s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma Yf0v {F}(s:state 64 F)dst key:undo_key s dst key ->Yf0t s dst key.
Proof.
intros(hp&r&H&A&R&Q);exists hp,r;exact(conj H(conj A(conj R(YeJL hp r key Q)))).
Qed.
Theorem Yf0w {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yf0t s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaV s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Tin Supported D ArgD Key Val Run.
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf0u s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yq target<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YCd s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YerZ s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YCd t top owns _ _(fun r=>proj1(middle_members front tail(YdP target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(YhY s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDk s t ret M Run)as Gl.
exists top,old,(pre++YdP target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdP target arrays::post))++warm=front++YdP target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yf0x {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->undo_key s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaV s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(Yf0w s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec(Yf0v s dst key K)).
Qed.
End QYl.
Module Qb8h.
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
Import QN QT QU QQ Qae QaT QZ Qbh Qau Qa0 QaC QaK Qg7 Qb8X Qsj Qcy QcN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb3 QYl Qkf.
Lemma Yf0y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yq row=tab/\YaS s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot(hq&row&Hq&Erow&Trunc)Arg Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(YiT s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd3 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaV s tx spec r ->Ybi s hp r ->YDw s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya9 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf0K s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
exact After.
Qed.
Lemma Yf0z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->undo_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(YiT s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd3 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(Yf0x s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qb8h.
Module Qb8i.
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
Import Qau Qbh QbG Qa0 QcP Qat Qfw Qae QaK QBU QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi Qit QdB Qbl QbC Qdi Qo0 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit QQ QbG Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbh Qbl QbC Qdi Qa0 Qa8 QAd.
Theorem Yf10 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:mapped s ->YFL s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->w2n tx+72<=ceiling ->List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybi s hp r) -> (forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YFL t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(YtE s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(YtE s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:YaD t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yp8 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yly s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDS s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qb8i.
Module Qb8j.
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
Open Scope N_scope.
Import Qad QcA Qat QaT Qab Qb2 QaK Qae Q0d Qcy Qau.
Import QAd Qas Qa8.
Import Qb8P Qb8i Q3o QeG QQ.
  Theorem Yf11 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(Yewi s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(YtE s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(YtE s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(YtE s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->Ybi s hp r)by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf10 s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:YaD t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YC in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(YrX s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybi t top r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(YtE t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YtE t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qb8j.
Module Qb8k.
Import Qb8W Qb8V Qb3.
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
Import Qaa QN QT QU QQ Qae QZ Qau Qat QaC QbU QoL QmE QaK Qas Qb2 QAd QnO Qa2 QzT QdJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QDO Qu3 Qb8j QzJ Qng Qxr Qab Qpt QIN QeG.
Theorem Yf12 {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj s=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ygu prior tab ->w2n msg+176<=w2n tab ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t/\Ycb s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old) (_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YD0 w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn s hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrX w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybi s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
pose proof(YwH s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yn t hp)by(unfold Yn in*;rewrite(Qpt.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c&k&Seg&Cin).
pose proof(YnV s hp r c k Rs Seg);unfold YC in Cin;lia. }
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YC in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf11 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm M Inv Layen Ht Al(conj(N.le_refl _)Lim)_ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a C;apply Early;unfold YC in C;lia|exact Warm0].
*apply(Yih s t tx Fields).
intros q J;pose proof(Yezk q J);unfold Yl;apply Early;rewrite Yo by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf0F head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply Writes;intros(c&k&Seg&Cin).
pose proof(Apart b len c k(or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold YU,YC in*;lia.
Qed.
End Qb8k.
Module Qb8l.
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
Import SourceSemantics.
Local Opaque guestAst.
Import Qgl Qat QdN.
Definition Yf13(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma Yf14 {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:w2n bs<=w2n tab ->YdQ s tab keys nodes ord pos size stride cap ->Ywl(Yf13 bs)tab stride keys nodes ord cap.
Proof.
intros Low((N0&O&H) &K&N1&Rest)b n Bound.
unfold Yf13 in Bound;unfold YoM,YU;repeat split;left;lia.
Qed.
End Qb8l.
Module Qb8m.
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
Import Qae Qh5 Qad QN QT Qa6 Qao Qbb Qgn Qab.
Import Parameters.
Import Qa8.
Import alignment.
Import Qau QaK QXJ Qg7 Qat QsM Qb8l.
Theorem Yf15 {F}(s t:state 64 F)hp r key value ret base bytes cell:Ybi s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yq r) ->YC base bytes cell ->memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Rest).
pose proof Lay as((NF&NO&Bound) &KL&KN&_).
apply(Yla s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(Yf14 s(Yq r) (Yq r)_ _ _ pos _ _ _(N.le_refl _)Lay base bytes Below).
Qed.
End Qb8m.
Module Qb8n.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qvn.
Open Scope N_scope.
Import combin.
Import QbA Qba.
Local Opaque evaluate Yi.
Lemma Yf16(addr:word 64)dm(Outside:~dm addr)ws:forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma Yf17 {F}(s t:state 64 F)e e0 r addr: ~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[exact(Yf16 _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma Yf18 {F}(s t:state 64 F)e e0 r addr: ~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as<- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Layout:~memaddrs start addr.
Lemma Yf19(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->Yqo(fst x)=true ->forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E.
pose proof(YJ _ _ Code _ _ Reach)as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YOh _ _ _ _ Step) (reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(YbJ _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve[exact(f_equal(fun m=>m addr) (Yaee _ _ _ _ _ _ E))|exact(f_equal(fun m=>m addr) (YaxO _ _ _ _ _ _ _ E))|exact(Yf17 _ _ _ _ _ _ Outside E)|exact(Yf18 _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (Yaef _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];injection E as<- <-;destruct v;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as<- <-;exact D|rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E);exact D].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E)D);auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact D].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;exact D].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;destruct k;exact D.
+destruct o as[[dst[[label[key body]]|]]|];try solve[injection E as<- <-;exact D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E)D).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail)D).
Qed.
End Footprint.
Theorem Yf1A {F}(s t:state 64 F)p r a:code s=Yi ->~memaddrs s a ->Yqo p=true ->evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(Yf19 p s a C Out(p,s)(reached_root _ _)Q r t E). Qed.
End Qb8n.
Module Qb8o.
Import Qb8W Qb8V Qb3.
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
Import Qaa QN QT QU QQ Qae QZ Qau Qat QaC QbU QoL QaK Qas Qb2 QAd QnO Qa2 QzT QdJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QDO Qu3 Qb8j QzJ Qng Qxr Qab QeG QB7 QrE Qb8m Qb8n QbA QjA QfA.
Theorem Yf1B {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj s=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ygu prior tab ->w2n msg+176<=w2n tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t/\Ycb s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old) (_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YD0 w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn s hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrX w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybi s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
destruct(YpY s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(Yf15 s t hp r key value ret(n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(YCD a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf1A s t _ _ a(proj1 M)Bad(YaxN _ _ _ _ setter_decl)Run). }
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YIf s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfK _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf11 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a C;apply Early;unfold YC in C;lia|exact Warm0].
*apply(Yih s t tx Fields).
intros q J;pose proof(Yezk q J);unfold Yl;apply Early;rewrite Yo by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf0F head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply(YIf s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:YS bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb&Ln&Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfK _ r)Apart b len(or_introl O))Within)))).
Qed.
End Qb8o.
Module Qb8p.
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
Import QDs Qhk Qau Qa8 Qat Qae Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaQ QaK QaC QIo QIz Q8H Qcw Qd6.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYG Qqv Qb3K Qsj QcN.
Definition Yf1C {F}(s:state 64 F)(dst:word 64):=forall hp row,Yn s hp ->Yq row=dst ->Ybi s hp row ->YDw s row.
Theorem Yf1D {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In spec tx_rows ->Yf1C s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaV s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&_&CatalogT&_&Strong&_)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:YaS s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence)Rt))).
assert(Q:forall x,YcM key(Yau target)x ->exists b len,YnU owns(front++tail)b len/\YC b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YemQ s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(YhY s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDk s t ret M Run)as Gl.
exists top,old,(pre++YdP target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdP target arrays::post))++warm=front++YdP target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qb8p.
Module Qb8q.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Q6f QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QIo QbU QJa Qln Qqv QeN Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcw Q6w Qfr Qb49 Qb3i Qkx Qb8p Qb4i QcN Qaxz.
Lemma Yf1E {F}(s:state 64 F)tx fs spec dst i:List.Forall2(YaV s tx)tx_rows fs ->List.NoDup(map Yq fs) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->List.In i[8;24;40;56] ->Yl s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows/\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];first[exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity] |exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity] |exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity] |exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer&InP&Eq).
destruct(List.In_nth_error _ _ Member)as(j&J);destruct(List.In_nth_error _ _ InP)as(k&K).
destruct(YET _ _ _ j spec Bind J)as(u&U& (_&Su) &_).
destruct(YET _ _ _ k peer Bind K)as(v&V& (_&Sv) &_).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as<-;apply Mut;now rewrite Eq.
Qed.
Theorem Yf1F(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1C s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaS t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzJ s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(Y0v s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeZ3;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1D s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaS s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcM key(Yau item)x ->exists b len,YnU extended peers b len/\YC b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(YerY s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCd t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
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
- apply(Yf1E s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDk s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y1b s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
Qed.
End Qb8q.
Module Qb8r.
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
Import Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QU QT.
Open Scope N_scope.
Import Ql5 Q6f Qb2 QcA.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC Qcy QcA QbU Qqv QeN QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa2 QYl Qb8q Qb8P Qo0 Qb4j.
Theorem Yf1G {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf0t s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf0w s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf0u s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yera s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCd t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaD t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st))).
{ rewrite(YbN(Yag true)_(YbK _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaV t tx)tx_rows freshNew).
{ apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(YhY t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(YhY t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1E s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDk s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y1b s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeDS s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YDk s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
Theorem Yf1H {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(Yf1G s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut(Yf0v s dst key K)).
Qed.
End Qb8r.
Module Qb8s.
Import Qb8V.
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
Import Qaa QN QT QU QQ QaT QZ Qa0 Qat QcP QbG QaC QbU Qas QAd QnO QzT QdJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QYl Qb8r.
Theorem Yf1I {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->Yf0t s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf1G s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yr2 s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YC in*;lia].
*apply(Yih s t tx Fields).
intros q J;pose proof(Yezk q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YC;rewrite Yo by lia;lia.
+intros x E.
assert(C:forall b len,YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0F head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Theorem Yf1J {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->undo_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(Yf1I head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot(Yf0v s tab key K)).
Qed.
End Qb8s.
Module Qb8t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaT Qae QaL Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qat.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qay Qau QbC QcN QaC.
Import QtD Qlc Qcy Qfk Qbl Qbh Qeh QeG Qat QkJ.
Definition YLD {F}(s:state 64 F)bs tx msg:=Ygb s tx(YD bs) /\Yb2 s bs tx/\Yky s msg 152/\Yky s msg 160.
Definition Yf1K {F}(s:state 64 F)tx(old warm:list table_instance)r:=List.In r old \/List.In r warm \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r).
Definition Yf1L {F}(s:state 64 F)bs tx msg old fresh warm a:=YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/exists r b len,List.In r((old++fresh)++warm) /\Yf1K s tx old warm r/\YV r b len/\YC b len a.
Lemma Yf1M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) -> (blk=false ->List.In(record_offset spec)[8;24;40;56]) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaS s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yf1L s bs tx msg old fresh warm a ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaS t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaV s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybq s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrw t hp stop q Grow);apply(YeU s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+left;rewrite ListEq;apply in_elt.
+right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem Yf1N {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygb s tx(YD bs) ->Yb2 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yf1L s bs tx msg old fresh warm a ->memory t a=memory s a) ->Ygb t tx(YD bs) /\Yb2 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf1M s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto)ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yf1M s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yf1M s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
Lemma Yf1O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->List.In off[152;160] ->Yky s msg off -> (forall a,Yf1L s bs tx msg old fresh warm a ->memory t a=memory s a) ->Yky t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H&_&_&_&_&_&MF&FH&_&_&_&_&W&Gr&_).
apply(Yebt s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows/\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd YaJ message_access_rows)|exists(List.hd YaJ(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec&In&E).
destruct(Ybq s msg _ _ spec W In)as(pre&q&post&Eq& (_&Sq) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(Ya9 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.
Theorem Yf1P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YLD s bs tx msg -> (forall a,Yf1L s bs tx msg old fresh warm a ->memory t a=memory s a) ->YLD t bs tx msg.
Proof.
intros Lay P Grow D B(Cache&Idx&Aa&Ak)K.
destruct(Yf1N s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C&I).
split;[exact C|split;[exact I|split]].
- exact(Yf1O s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B(or_introl eq_refl)Aa K).
- exact(Yf1O s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B(or_intror(or_introl eq_refl))Ak K).
Qed.
End Qb8t.
Module Qb8u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat QbC QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaK QaC.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb8q Qb8t Qb8f QDO QeG Qxr Qbi.
Import SourceSemantics.
Import QN QZ.
Local Opaque evaluate Yi.
Definition Yf1Q {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=YS bs pl rows n bo arr tx log builder fence first b len \/exists q,List.In q((old++fresh)++warm) /\Yf1K s tx old warm q/\YV q b len.
Lemma Yf1R {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yu9 s bs pl rows n bo arr tx log builder msg fence first inners -> (forall p,Ygu prior p ->exists q,List.In q inners/\Yq q=p) -> ((exists off,List.In off[16;32;48;64] /\Yl s tx off=Word tab) \/Ygu prior tab) ->exists r,Yq r=tab/\Ybi s hp r/\ Yav(Yf1Q s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv[(off&Ioff&Slot)|Rg].
- destruct(YYw off Ioff)as(spec&Tin&Mut&Eq);subst off.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&ND&_).
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q&J&Peer&Seg)]Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->Yq item<>Yq q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq item)ND).
rewrite<-map_app,E;apply in_map;rewrite<-app_assoc;exact In. }
destruct Peer as[O|[W|(i&Off&Same)]].
+apply Ne;apply in_or_app;now left.
+apply Ne;repeat(apply in_or_app;right);exact W.
+intros SameAddr;apply(Yf1E s tx fresh spec(Yq item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r&I&Addr).
destruct(YD0 s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R&A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q&J&_&Seg)]Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.
Lemma Yf1S {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yf1L s bs tx msg old fresh warm a ->exists b len,Yf1Q s bs pl rows n bo arr tx log builder fence first old fresh warm b len/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YC b len a.
Proof.
intros Lay D;pose proof Lay as(_&_&_&_&_&FM&MF&_&_&_&_&_&_&Gr&_&Bounds).
destruct D as[B|[T|[M|(q&b&len&J&Peer&Seg&C)]]].
- assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L&K&U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold YC in*;lia.
- pose proof(proj1(proj1 Gr q J))as(L&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qb8u.
Module Qb8v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat Qae Qaa QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaK.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb8t QzJ Qxr QB7 QoL Qng Qpt QmE QrE.
Import SourceSemantics.
Import QN QQ QZ Qaa Qae.
Local Opaque evaluate Yi.
Import Qab Qb8u QtD Qeh Qb8e.
Lemma Yf1T {F}(s t:state 64 F)bs tx msg:Yj t=Yj s ->YLD s bs tx msg ->YLD t bs tx msg.
Proof.
intros Fr(C&I&A&K).
split;[exact(Yxa s t _ _ C(f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(Yd1 s t bs tx Fr I)(conj(Yf0e s t msg 152 Fr A)(Yf0e s t msg 160 Fr K))).
Qed.
Theorem Yf1U {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->YLD w bs tx msg -> ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/Ygu prior tab) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YLD fin bs tx msg/\(forall i,i=152 \/i=160 ->Yl fin msg i=Yl w msg i).
Proof.
intros(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame M Reads Tr T K Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yl in Tr;rewrite Mem in Tr.
destruct(Yf1R w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv Tr)as(r&Addr&Ready&Apart).
assert(Rs:Ybi en hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T.
assert(Keep:forall a,Yf1L w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite<-Mem.
destruct(Yf1S w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
destruct Run as[Del|(value&V&SetRun)].
- apply(YwH en fin r hp rv Rs(proj1 M)T Del).
intros(c&k&Hit&Cont);pose proof(Apart b len c k R Hit);unfold YU,YC in*;lia.
- apply(YIf en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(YfK _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value&V&SetRun)].
+destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
assert(P:Yn fin hp)by(unfold Yn;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(Yf1P w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
+destruct(evaluate_invariants _ _ _ _ SetRun)as(D&_&B&_).
destruct(YpY en fin hp rv M Hen Al Lim SetRun)as(_&top&P&_&Span).
exact(Yf1P w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
- intros i J;unfold Yl;apply Keep;right;right;left;unfold YC;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yo by lia;lia.
Qed.
End Qb8v.
Module Qui.
Import Qb8W Qb8V Qb4k Qb8g QaS Qjq Qpt Qb3 Qb8h QaQ.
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
Import QN QQ QzT Qas QT Qb8P Q2P QsB Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ QU Qab QzJ Qb4g QU0 Qw9 QaE QGU Qb4f QaC QnK QOv QdO QjN QJ Qng QdE QcN QMq QKX Qau Qae Qxr Qb8f Qb8k Qb8o Qb8s Qad QDq Qj1 QmE Qpt Qat QaQ Qa2.
Definition YkR {F}(x y:state 64 F):= (forall a,w2n Yy<=w2n a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x/\ (forall low,YaK low(globals x) ->YaK low(globals y)).
Lemma Ynr {F}(s t:state 64 F):Yj t=Yj s ->YkR s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma YpB {F}(s t u:state 64 F):YkR s t ->YkR t u ->YkR s u.
Proof.
intros(A&B&Dom&Mono)(C&D&Dom2&Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import Qb8t Qb8v.
Definition YrV {F}(x y:state 64 F)bs tx msg:=YLD x bs tx msg ->YLD y bs tx msg/\ (forall i,i=152 \/i=160 ->Yl y msg i=Yl x msg i).
Lemma Yz1 {F}(x y:state 64 F)bs tx msg:Yj y=Yj x ->YrV x y bs tx msg.
Proof.
intros Same R;split;[exact(Yf1T x y bs tx msg Same R)|].
intros i _;unfold Yl;now rewrite(f_equal(@memory _ _)Same:memory y=memory x).
Qed.
Lemma YAX {F}(x y z:state 64 F)bs tx msg:YrV x y bs tx msg ->YrV y z bs tx msg ->YrV x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry&K);destruct(B Ry)as(Rz&L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma Ycv(s t:state 64 F):Yj t=Yj s ->G s ->G t.
Proof.
intros Same(Pair&Order);split.
- eapply Yezq;[exact Same|exact Pair].
- exact(Yf0H bs pl bo msg tx head s t(f_equal(@memory _ _)Same)Order).
Qed.
Definition Yf1V(en:state 64 F)prior(tab key:word 64):Prop:=exists hp r,Yn en hp/\Yq r=tab/\YaS en hp r/\YZV hp r key/\ ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/ (Ygu prior tab/\Yau r=32/\w2n packet+96<=w2n tab)).
Lemma Yf1W(w en:state 64 F)count prior tab key:Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YTl(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n(count-n2w 1)%w<w2n count ->Yl w(YhD log(count-n2w 1)%w)0=Word tab ->Yl w(YhD log(count-n2w 1)%w)8=Word key ->Yw9 w tx address prior tab key ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Yf1V en prior tab key.
Proof.
intros(n0&L&N&_& (hp&outer&members&Reg&_&Id&Dir&_&Keys&Inner) &_&_&OH&_)Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as<-.
destruct Dir as(_&Slot&_&_&H&_&_&_& (Ro&_&Rows&_) &_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)Frame).
assert(Be:be en=be w)by exact(f_equal(@be _ _)Frame).
assert(Hp:Yn en hp).
{ unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,YlN w log(w2n count)hp r ->Yq r=tab ->YZV hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k&K&Gk);rewrite Key in K;injection K as<-;exact Gk. }
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r&Sr&Tr&_&Hist).
assert(Er:Yq r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yij w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold Yl;rewrite Mem;exact Sl].
- assert(Er:Yq outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(Yij w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold Yl;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r&Ir&Er&Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yij w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.
  Theorem Yf1X(x ep:state 64 F):mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(QdE.epilogue_call,x)=(None,ep) ->(G ep/\Ycb x ep bs tx msg fence first) /\YkR x ep/\YrV x ep bs tx msg/\Yf0k x ep bs tx msg fence first log/\YJW x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(YeYE x ep(proj1 M)Run)as[Fr|(e&last&sw&Fe&Snap&ArgSnap&W&Stop&Fl)].
- exact(conj(conj(Ycv x ep Fr Gx)(Ya4 x ep bs tx msg fence first Fr))(conj(Ynr x ep Fr)(conj(Yz1 x ep bs tx msg Fr)(conj(Yf0m x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last/\Ycb x last bs tx msg fence first) /\YkR x last/\YrV x last bs tx msg/\Yf0k x last bs tx msg fence first log/\YJW x last log).
{ destruct End as((Gt&Pres) &Prot&R&Words&Pass).
exact(conj(conj(Ycv last ep Fl Gt)(Yfc x last ep bs tx msg fence first Pres(Ya4 last ep bs tx msg fence first Fl)))(conj(YpB x last ep Prot(Ynr last ep Fl)) (conj(YAX x last ep bs tx msg R(Yz1 last ep bs tx msg Fl))(conj(Yf0l x last ep bs tx msg fence first log Fl Words)(Yerh x last ep log Fl Pass))))). }
pose proof(Ycv x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact M).
destruct(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\(G last/\Ycb x last bs tx msg fence first) /\YkR x last/\YrV x last bs tx msg/\Yf0k x last bs tx msg fence first log/\YJW x last log)by exact(proj2 Post).
pose proof(Ynr x e Fe)as Pe.
pose proof(Yz1 x e bs tx msg Fe)as Re.
pose proof(Ya4 x e bs tx msg fence first Fe)as PeR.
pose proof(Yf0m x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw& (Gw&Pres) &Pw&Rw&KeepW&PassW).
pose proof(YerV e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfF journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YI _ _ _ _ B Mw)|].
destruct(Yaps w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJW(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Ycv;[exact FrEn|].
eapply Yv2;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yf1W w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(Yerh x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW&Keep).
destruct Target as(h&rr&Hh&Addr&Row&Zone&_).
pose proof(proj1(proj1 Gx))as(h0&os&fs&ws&P0&_&Lim0&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw&Hw&Lhw&_).
assert(Hen:Yn en hw).
{ unfold Yn;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yn in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1&os1&fs1&ws1&P1&_&_&_&TxEnd&FM&MF&FH&_).
assert(h1=h)by(unfold Yn in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(Yerg w en fin log b len extra tab count h rr key rv GrW Lo Sz ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K ltac:(destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right];exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]))as(GrF&Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(Yf0l x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(Yf0o w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite<-(KeepW owns Rx b len Ob Clear a A).
rewrite<-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h&rr&Hh&Addr&Row&Zone&Which).
refine(Yf0i en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered&Width&High)];[now left|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr)Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YAX x fin u bs tx msg _(Yz1 fin u bs tx msg FrU)).
apply(YAX x w fin bs tx msg Rw);intro R.
refine(Yf1U w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv LiveW FrEn Men R _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YpB x fin u _(Ynr fin u FrU)).
apply(YpB x en fin).
- apply(YpB x w en Pw).
refine(YpB w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ynr _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&P&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h&rr&Hh&Addr&Row&_).
pose proof(proj1(proj1 Gen))as(h0&os&fs&ws&P0&_&Lim&_).
assert(h=h0)by(unfold Yn in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&P&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YHF low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(YwH en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(Yjm en h rr c len Row Seg);unfold YC in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
exact(YM3 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin/\Ycb en fin bs tx msg fence first).
{ split;[exact(Ycv fin u FrU(proj1 End))|].
apply(Yfc x w u bs tx msg fence first Pres).
apply(Yfc w en u bs tx msg fence first(Yf0o w en bs tx msg fence first count FrEn)).
exact(Yfc en fin u bs tx msg fence first(proj2 End)(Ya4 fin u bs tx msg fence first FrU)). }
pose proof(Yqg en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At&Eval)|(At&Eval&Value)].
+destruct Target as(h&r0&Hp&Addr&Row&_& [(off&Ioff&Slot)|(Reg&Width&High)]).
*destruct(YYw off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf0h head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(Yf0y en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
*exact(Yf12 head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
pose proof Target as(h&r0&Hp&Addr&Row&Zone& [TxSlot|(Reg&Width&High)]).
*destruct TxSlot as(off&Ioff&Slot).
destruct(YYw off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf1J head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Yf0z en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
*exact(Yf1B head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End Qui.
Module Qb8w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbl QZ QT QU Qaa Qsj QQ Qcy QmE Qpt QaK QaQ QN Qat Qau QaT Qae QdJ QbC Qa0 Qfk QcN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yf1Y {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop)row tab ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:Ydd s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Fields row Member)as(hr&item&Hi&Si&Live).
unfold Yn in Hi;rewrite H in Hi;injection Hi as<-.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(Ybq s tx _ _ row Tx Member)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 Live) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(YwH s t item hp ret(proj1 Live)(proj1 M)Arg Run)as Keep.
assert(W:forall b len x,extra b len ->YC b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold YU in D;unfold YC in*;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I(proj1 M)Run)as Gl.
assert(P:Yn t hp)by(unfold Yn;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaS s hp r ->exists q,Yq q=Yq r/\Yau q=Yau r/\YaS t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(Yq r=Yq item))as[Eq|Ne].
- assert(E:r=item)by(exact(Ya9 s hp hp r item(proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(Yd4W s t hp item ret(proj1 Live)(proj2 Live)(proj1 M)Arg Run)as(Deleted&New).
destruct(proj1 Live)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(YeU s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2 Group item r InItem I(not_eq_sym Ne)b len addr size Seg Target)as D.
unfold YU in D;unfold YC in*;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya9 s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yq q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb8w.
Module QQo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb QbL Qao QBG.
Import list.
Import Qcu QsL QU5 QE6 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao.
Import lemmas.
Import QE6.
Import ProtectedGlobal Qa3D.
Import Qzs.
Definition YEU:=match YcRJ with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
End QQo.
Module Qb8x.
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
Import QuM QQo QaMi.
Theorem Yf1Z {F}:@YEo F YEU.
Proof. apply(YcOZ _(@YcOa F 24));vm_compute;reflexivity. Qed.
End Qb8x.
Module QPW.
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
Import QuM QlW QjD QDP.
Lemma Yf1a {F} f args key h: @YEo F h ->@YEo F(panLang.Call(Some(None,Some(strlit "EvmErr",(key,h))))f args).
Proof.
intros Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in E.
+destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exact(Safe(set_var key exn(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
+injection E as Z _ _;subst tag;discriminate Tag.
Qed.
Definition Yf1b:=match YbOY with|Dec _ _ _(panLang.Call(Some(_,Some(_,(_,h))))_ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:YbOY=Dec(strlit "err")One(Const(n2w 0)) (panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yf1b))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)Yf1b=true/\ evm_error_free(evm_safe_callee 16)Y1w=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf1c {F}:@YEo F YcE.
Proof.
destruct failed_prefix_shape as(Outer&Snap&Cond);rewrite Outer;apply YbO9.
- rewrite Snap;apply YbO8;rewrite Cond;apply YbO9.
+rewrite create_handler_shape;apply YbO8,Yf1a.
exact(YBb _(@Yn2 F 16)_(proj1 create_handler_safe)).
+exact(YBb _(@Yn2 F 16)_(proj2 create_handler_safe)).
- exact(YBb _(@Yn2 F 16)panLang.Skip eq_refl).
Qed.
End QPW.
Module QkQ.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qb9 Qg7 ProtectedGlobal Qag.
Definition delete_family:=YdB(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qao Qcy Qjm Qbu QaQ QaT.
Lemma YyR {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:Y7 s bs tx msg fence first owns ->Yn s hp ->Yfs s floor child a b ->Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->Yfs s hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Ac St.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yq a=Yq ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yq b=Yq ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Ya9 s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya9 s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
destruct C as(P1&P2&W1&W2&L1&L2&Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _(conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.
End QkQ.
Module Q7M.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qao QaQ Qbu.
Open Scope N_scope.
Definition Yf1d {F}(s:state 64 F)child:Prop:=exists bs tx msg fence first owns,Y7 s bs tx msg fence first owns/\Y8(memory s)child 168=Y8(memory s)msg 152/\Y8(memory s)child 176=Y8(memory s)msg 160.
End Q7M.
Module Qb8y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QZ QfG QaH QJ Qaf Qa4 FrameIterationWork QaR Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Import Qae QQo QBA Qbk QaA Qaa Qad Qrl Qbb QJ.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
Import Qbs Qec.
Import Qdb QlA.
Definition Yf1e {F}(s en:state 64 F)(hp:word 64):=exists msg key,Ya s(strlit "msg")msg/\Ya en(strlit "addr")key/\ (w2n(msg+n2w 32)%w+8<=w2n hp ->Yl s msg 32=Word key).
Theorem Yf1f {F}(s t:state 64 F)hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YEU,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YEU s(Yh guestFn_set_code)en/\ Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\ evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\ Qab.Yj t=Qab.Yj fin/\Yf1e s en hp/\ (forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&AlAt&Al&At&Tail& ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdX st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yo in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(YdA q _ _ _ _(Ynh q eq_refl)Tail)as(u&Copy&Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(YdA q _ _ _ _(Ynh q eq_refl)Next)as(v&SetCall&End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(Ydi c u None _ _ Copy)as(bd&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(CodeAt:code c=Yi)by exact(YJ _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YX7 st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct(Ydi u v None _ _ SetCall)as(bd&env&sh&value&fin&Ent&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg4 u _ _ Read)as(key& ->).
destruct(YJV u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YOF st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yy)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yab hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(Yp5 _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj _(conj _(conj Body(conj Last(conj _ _)))))))))).
- eapply(Yd3R s u);[reflexivity|exact Heap].
- change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals u)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+intro Bound;unfold Yl in*;rewrite<-Cell;symmetry;apply OutsideCopy;auto.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
Theorem Yf1g {F}(s t:state 64 F)hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YEU,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YEU s(Yh guestFn_set_code)en/\ Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\ evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\ Qab.Yj t=Qab.Yj fin/\Yf1e s en hp.
Proof.
intros M HP Max Narg Small Run.
destruct(Yf1f s t hp n ret M HP Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&E&Last&Addr&_).
exists en,fin,v;auto 12.
Qed.
End Qb8y.
Module QyO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbl QZ Qlc Qaa Qcy Qbi QaQ Qat Qau QaT Qae QdJ QbC Qa0 Qfk QcN Qco.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yf1h {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
rewrite BG,Bs in B;injection B as<-;rewrite TG,Ts in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaJ) ->Yl s base(record_offset spec)=Word(Yq r) ->YaS s hp r ->YaS t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\ Yl s base(record_offset spec)=Word(Yq item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybq s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item I)as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya9 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(Yrw t hp stop r Grow);apply(YeU s t hp r Tr Dom Byte).
intros x len a Seg[Low End];destruct Ready as(Base&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live Base Wide x len Seg)as(Lo&_&Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold YU in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(Yih s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists stop,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Write;[exact Val| | |]];rewrite Yo by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+exact(conj(Row bs YaJ q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
Theorem YOP {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(Yf1h s t bs tx msg fence first hp stop owns packet bytes low Group H T Grow Room Guard B G Dom Byte(N.le_trans _ _ _ Low(N.le_add_r _ _))).
Qed.
Theorem Yf1i {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(YOP s t bs tx msg fence first hp stop owns packet bytes 0 Group H T Grow(or_introl Room)Guard B G Dom Byte(N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.
Theorem Yf1j {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_&_&_&_&_&_&_&_&_&Low&_).
exact(Yf1i s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End QyO.
Module QFe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QT QU Qb8x Qbn QQ QQo Qb8y QJ QyO QcB Qkq QaQ Qae Qbs Qq1 Qco Qad.
Open Scope N_scope.
Lemma YuA {F}(s t:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->table_heap_frame s t h top ->Yaw s ->Yaw t.
Proof.
intros Group[H T A S B G Dom Byte Keep].
pose proof Group as(h0&os&fs&ws&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(Yf1j s t bs tx msg fence first h top owns h 0 Group H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)).
Qed.
Theorem Yf1k {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>YbE st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 -> (forall en fin hp ret,reached YEU s(Yh guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yy ->Yn s hp ->Yf1e s en hp ->reg en ->evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->Yaw en ->reg fin/\Yaw fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YEU,s)=(r,t) ->YaZ r ->reg s ->Yaw s ->reg t/\Yaw t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf1Z s t err(proj1 M)Run). }
2:{ exfalso;refine(YdNc _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf1g s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(Yhr s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec(YuA s en bs tx msg fence first owns _ _(proj1 Init)Heap Links))as(Rt&L&W).
split;[exact(Ygz fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(Ycc fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QFe.
Module Qb8z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbl QZ Qlc Qaa Qbh Qcy QaK QaQ QN Qat Qau QaT Qae QdJ QbC Qa0 Qfk QcN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Definition Yf1l {F}(s t:state 64 F)bs tx(extra:word 64->N->Prop):=forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Ydd s hp extra(old++fresh) ->exists stop,Yn t stop/\w2n hp<=w2n stop/\ forall b len x,YnU extra(old++fresh)b len ->YC b len x ->memory t x=memory s x.
Theorem Yf1m {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop):Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->Y7 t bs tx msg fence first extra ->memaddrs t=memaddrs s ->be t=be s ->Yf1l s t bs tx extra ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links(h2&o2&f2&w2&_&_&_&_&_&_&_&_&Bt&Tt&_)Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:Ydd s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Frame hp old fresh H Block Tx Group)as(stop&P&Span&Keep).
assert(W:forall b len x,extra b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
assert(Next:forall r,List.In r(old++fresh) ->YaS s hp r ->exists q,Yq q=Yq r/\Yau q=Yau r/\YaS t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(Yrw t hp stop r Span);apply(YeU s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya9 s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yq q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb8z.
Module Qb90.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QT QU QDO QQ Qb8z QST QmE QsM QjC Qpt QaK Qnl QaQ QN Qat Qau Qjq Qae Qa8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Lemma Yf1n {F}(s:state 64 F)hp r c k:Ybi s hp r ->YV r c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YQ5 s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIm,Ytg in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yc5,Qau.table_stride in*;nia.
Qed.
Definition Yf1o {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(body:prog 64):=exists items r,Yu9 s bs pl rows n bo arr tx log builder msg fence first items/\ List.In r items/\Ya s(strlit "t")(Yq r) /\ (body=insert ->exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value).
Theorem Yf1p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:let extra:=YS bs pl rows n bo arr tx log builder fence first in Y7 s bs tx msg fence first extra ->mapped s -> (body=insert \/body=del) ->Yf1o s bs pl rows n bo arr tx log builder msg fence first body ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yf1l s t bs tx extra.
Proof.
intros extra(h&os&fs&ws&Lay)M Kind(items&r&Ext&InR&T&Args)Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&Bo&To&_&Group&_&Range).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Ywq s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Ywq s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(YD0 s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready&Sep).
assert(Apart:Yav(YnU extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q&Q&I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key&value&K&V).
destruct(YHF(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)as(stop&P&Span&Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct O as[Own|(q&Q&Seg)];[exact(Range b len Own)|].
exact(Yf1n s hp q b len(proj1(proj1 Rows q Q))Seg). }
destruct Fit as(Low&Width&Bound).
exact(Yla s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound(proj1(YfK _ r)Apart b len O)C).
- exists hp;split.
+unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto) (proj1 M)Run);exact Hp.
+split;[lia|]. intros b len x O C;apply(YwH s t r hp ret Ready(proj1 M)T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold YU in D;unfold YC in*;lia.
Qed.
End Qb90.
Module Qb91.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB QEH QkK Ql5 Qiy QT Qag QU Qel QD2 QMn QtM QQ Qadu QwJ QJw QXD Qb4h QoL QsM QN0 Qaj4 Qbi QaK Qat Qau QrE Qae Qa8 QcN Qad.
Open Scope N_scope.
Import finite_map.
Import panLang.
  Definition Y0l hp r key:Prop:= (w2n Yy<=w2n key/\w2n key+Yau r<=dimword 64) \/YKg hp r key.
Lemma Yf1q {F}phase(s:state 64 F)hp r key:YaS s hp r ->aligned 3 hp ->YdaS phase s hp r key ->Y0l hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:Y96 hp r key ->YKg hp r key).
{ intro R;pose proof Row as((_&_&_&_&_&_&_&End&pos&_&_&_&Lay&_) &_).
exact(proj2(YdBP s(Yq r)hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_&Res)];[exact(Rel R)|exact Res].
Qed.
Theorem read_result {F}(s t:state 64 F)hp r key value ret:YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Y0l hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaS t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp nodes order).
Proof.
intros R H A B[(Hi&Fit)|Res]M T K V Run.
- exact(YdEl s t hp r key(Word value)ret R H A B Hi Fit M T K V Run).
- exact(YeIc s t hp r key value ret R H A B Res M T K V Run).
Qed.
Theorem Yf1r {F}(s t:state 64 F)hp owns r rows key value ret:YaS s hp r ->Ydd s hp owns(r::rows) ->(forall q,List.In q rows ->Yq r<>Yq q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Y0l hp r key ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (YdP r new=r \/w2n hp<=w2n(array_keys new)) /\YaS t stop(YdP r new) /\Ydd t stop owns(YdP r new::rows) /\ forall b n a,YnU owns rows b n ->YC b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yav(YnU owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YnU owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcI _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,YnU owns rows b n ->YC b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Yla s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(YfK _ _)Full b n O)C). }
destruct(YpY s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdP r a=r \/w2n hp<=w2n(array_keys a)) /\ YaS t stop(YdP r a) /\Yav(YnU owns rows)(YdP r a)).
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YrR _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeX8 t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdP r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yma s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCO;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
Local Abbreviation body:=(Yh guestFn_htab_set).
  Theorem Yf1s {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Y0l hp dst key ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaS s hp dst ->Ydd s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuV segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Yw6 segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (YdP dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YcW t top directory more records zones/\Yp2 hp segments records zones more records zones/\ YaS t top(YdP dst arrays) /\Ydd t top owns(YdP dst arrays::rows) /\ (forall r,List.In r(YdP dst arrays::rows) ->YuV more records zones r) /\ (forall b len a,YeK s hp directory segments records zones b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YnU owns rows b len ->YC b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeK s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydd s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YCT s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yn1 s hp directory segments records zones Dir b len Piece)]. }
destruct(Yf1r s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yw6 segments hp top).
assert(Shape:more=segments \/(more=Yqk segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yw6;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yp8 s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YerX s t hp top directory segments records zones dst(YdP dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb91.
Module Qb92.
Import Qb8V.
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
Import QaC QzT Qb91 Qb8P Qbl QYG Qb2 Qas Ql5 QeN Qo0 Q6f Qdi QZ QT Qa2 QU QbU Qaa QcP QQ QnO QAq Qbh QbG Qcy Qb8q Qqv QaK QaQ QN Qat Qau Qhk QAd QaT Qae Qa8 QdJ QbC Qa0 QcN QcA.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque Yi evaluate.
  Definition Yf1t {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yq r=dst/\YaS s hp r/\Y0l hp r key.
Lemma Yf1u {F}(s:state 64 F)dst key hp r:Yf1t s dst key ->Yn s hp ->Yq r=dst ->Ybi s hp r ->YaS s hp r/\Y0l hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya9 s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Theorem Yf1v {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yf1t s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaV s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybi s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Tin Supported D ArgD Key Val Run.
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf1u s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yq target<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YCd s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yf1r s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YCd t top owns _ _(fun r=>proj1(middle_members front tail(YdP target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(YhY s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDk s t ret M Run)as Gl.
exists top,old,(pre++YdP target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdP target arrays::post))++warm=front++YdP target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yf1w {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1t s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDj bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1v s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf1u s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yf1s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCd t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaD t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yq st))).
{ rewrite(YbN(Yag true)_(YbK _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaV t tx)tx_rows freshNew).
{ apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(YhY t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(YhY t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1E s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDk s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y1b s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeDS s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YDk s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
Theorem Yf1x {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->Yf1t s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf1w s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yr2 s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YC in*;lia].
*apply(Yih s t tx Fields).
intros q J;pose proof(Yezk q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YC;rewrite Yo by lia;lia.
+intros x E.
assert(C:forall b len,YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0F head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qb92.
Module Qb93.
Import Qb91.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qcw QT QU Qb3J QQ QAq QaK Qat Qau Qhk Qae Qa8 QcN Qad.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yf1y {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yq(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (Y0l hp dst key \/((forall x,YcM key(Yau dst)x ->exists b len,YnU owns(pre++post)b len/\YC b len x) /\ w2n key+Yau dst<=dimword 64)) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaS s hp dst ->Ydd s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (YdP dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaS t top(YdP dst arrays) /\Ydd t top owns(pre++YdP dst arrays::post) /\ forall b len x,YnU owns(pre++post)b len ->YC b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yq dst<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq post)(Yq dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YCd s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct Query as[Resident|(Query&Fit)]; [pose proof(Yf1r s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step|pose proof(YemP s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];destruct Step as(top&arrays&P&A&Span&Origin&New&Rows&Frame);exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));exact(YCd t top owns _ _(fun r=>proj1(middle_members pre post(YdP dst arrays)r))Rows).
Qed.
End Qb93.
Module Qb94.
Import Qb92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qbl QZ Qlc QT QU Qaa QQ Qbh Qcy QaK QaQ QN Qat Qau QaT Qae QdJ QbC Qa0 Qfk QcN Qco QhE Qb93 QYl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yf1z {F}(s:state 64 F)tab key:Yf0t s tab key ->Yf1t s tab key.
Proof.
intros(h&r&H&A&R&Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.
Theorem Yf20 {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s -> (in_block=true ->row=YaJ) ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (Yf1t s tab key \/ (w2n key+record_key_size row<=dimword 64/\ (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a))) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:Ydd s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaS s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya9 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya9 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yf1y s t hp extra pre item post key value ret M Arg K V Unique Range ltac:(destruct KeyInput as[Res|(Fit&Query)]; [left;exact(proj2(Yf1u s tab key hp item Res H ltac:(congruence) (proj1 Live))) |right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]])H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaS s hp r ->exists q,Yq q=Yq r/\Yau q=Yau r/\YaS t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(YdP item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];apply(Yrw t hp stop r ltac:(lia));apply(YeU s t hp r Tr Dom Byte);intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya9 s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yq q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yf21 {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s -> (in_block=true ->row=YaJ) ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yaw t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(Yf20 s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V(or_intror(conj Fit Query))Run).
Qed.
End Qb94.
Module Qb95.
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
Import Qb3 QT Qa2 QU QDO Qu3 QeG QQ QmE Qpt QaK QN Qat QB7 Qau QrE Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem Yf22 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/exists value,Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->Ycb s t bs tx msg fence first.
Proof.
intros M(hp&old&fresh&warm&Layen)Ext Ir T K Run0.
destruct(YD0 s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)as(Rs&Apart).
pose proof Layen as(Hen&Al&Lim&_).
destruct Run0 as[Run|(value&V&Run)].
- pose proof(YwH s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yn t hp)by(unfold Yn in*;rewrite(Qpt.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YC in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto.
- destruct(YpY s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YIf s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfK _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End Qb95.
Module Qb96.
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
Import QaC QfJ Qb4k Qui Qb8f QYl Qas QZ QU QDO QzJ Qw9 Qng QeG QQ Qb4f Qab Qb8w QFe Qb8z Qb90 Qb94 QOv QaQ QN Qau Qae Qco QT QDq Qj1 QmE Qpt Qat Qa2 Qjq Qb3 Qb8h Qb95 QaE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yf23 {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:let builder:=BuilderKeyBuffer buf in mapped w ->Yaw w ->Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->(Yaw u/\YkR w u) /\ Ycb w u bs tx msg fence first/\YJW w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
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
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YTl(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YD0 w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yq q));unfold sourceBase in Low;lia. }
pose proof(Yf1W w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Old:Y7 w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:Y7 en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(YrX w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws Lay P Al(conj(N.le_refl _)Lim)Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:Yu9 en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yn in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(YrX en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(Yerd w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:Yaw en).
{ refine(YuA w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
destruct Target as(h0&rr&Hh&Addr&Row&Zone&Which).
assert(h0=h)by(unfold Yn in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(Yfc w en u _ _ _ _ _(Yf0o w en _ _ _ _ _ count FrEn) (Yfc en fin u _ _ _ _ _ _(Ya4 fin u _ _ _ _ _ FrU))).
destruct Which as[(off&Ioff&Slot)|(Reg&_)].
+destruct(YYw off Ioff)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
destruct Update as[Del|(v&V&SetRun)].
*exact(Yf0y en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row))))T Del).
*exact(Yf0z en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone)))))T K V SetRun).
+destruct(Cv tab Reg)as(r0&Ir&E).
exact(Yf22 en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv Men R ExtEn Ir ltac:(now rewrite E)K Update).
- apply(Yerh w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1&_&_&_&P1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in P1;rewrite H in P1;injection P1 as<-.
destruct(Bounds _ _ Regs)as(Lg&_&Bound).
exact(Yerg w en fin log b len extra tab count h rr key rv Gr Lo Size(Fit h H)Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(YpB w fin u _(Ynr fin u FrU)).
apply(YpB w en fin).
- refine(YpB w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ynr _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&Ptr0&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0&rr&Hh&Addr&Row&_).
assert(h0=h)by(unfold Yn in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&Ptr0&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YHF low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(YwH en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(Yjm en h rr c len Row Seg);unfold YC in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
exact(YM3 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbN k _(YbK k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
apply(Ycc fin u FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone& [(off&Ioff&Slot)|(Reg&_)]).
- destruct(YYw off Ioff)as(spec&Tin&Mut&Eq).
rewrite<-Eq in Slot.
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+exact(Yf1Y en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0).
exact(Yf20 en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln ltac:(intro Bad;discriminate Bad)Tin Slot Men T K V(or_introl(Yf1z en tab key(Yf0v en tab key(ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone))))))))Ev).
- destruct(Cv tab Reg)as(r&Ir&E).
assert(Arg:Ya en(strlit "t")(Yq r))by(now rewrite E).
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+pose proof(YeX0 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf1m en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf1p en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_intror eq_refl)_ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0).
pose proof(YeX0 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false ExtEn Ir R Men Arg K(fun _=>ex_intro _ old V)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf1m en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf1p en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_introl eq_refl)_ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End Qb96.
Module Qb97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaK Qcy.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qng QaE Qw9 Qb4k QzJ QaQ QbC Qb8f.
Lemma Yf24(P:word 64->Prop)(rows:list table_instance):exists selected,List.NoDup(map Yq selected) /\ (forall r,List.In r selected ->List.In r rows/\P(Yq r)) /\ (forall tab,P tab ->List.In tab(map Yq rows) ->List.In tab(map Yq selected)).
Proof.
induction rows as[|r rows(xs&ND&Sub&Cover)].
- exists[];split;[constructor|split;intros;contradiction].
- destruct(classic(P(Yq r) /\~List.In(Yq r)(map Yq xs)))as[(Yes&Fresh)|Skip].
+exists(r::xs);split;[constructor;assumption|split].
*intros q[<-|I];[split;[now left|exact Yes]|destruct(Sub q I);split;auto;now right].
*intros t Pt[E|I];[now left|right;exact(Cover t Pt I)].
+exists xs;split;[exact ND|split].
*intros q I;destruct(Sub q I);split;auto;now right.
*intros t Pt[<-|I];[apply NNPP;intro N;exact(Skip(conj Pt N))|exact(Cover t Pt I)].
Qed.
Definition YGK {F}(x:state 64 F)tx log b len:=forall count i hp r,FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n i<w2n count ->Yl x(YhD log i)0=Word(Yq r) ->Yn x hp ->Ybi x hp r -> ~(exists off,List.In off[16;32;48;64] /\Yl x tx off=Word(Yq r)) ->forall c k,YV r c k ->YU b len c k.
Import Qxr.
Theorem Yf25 {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior owns b len(extra:word 64->Prop):Ysg x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Y7 x bs tx msg fence first owns ->owns b len ->YGK x tx log b len -> (forall t,extra t ->Ygu prior t) -> (forall hp r,Yn x hp ->Ybi x hp r ->extra(Yq r) ->forall c k,YV r c k ->YU b len c k) ->Yerb x log b len extra.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv) (h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)O Sep Regs Clear.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>extra tab \/exists i,w2n i<w2n count/\Yl x(YhD log i)0=Word tab).
destruct(Yf24 P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as[X|(i&Lt&T)];[exact(Clear hp r H R X c k Seg)|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yl x tx off=Word(Yq r)))as[(off&Io&S)|No].
-- destruct(YYw off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybq x tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Aq).
assert(q=r)by(apply(Ya9 x h hp q r Rq R);congruence).
subst q;exact(Aq b len c k O Seg).
-- exact(Sep count i hp r N Lt T H R No c k Seg).
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;apply Cover;[now left|apply in_map_iff].
destruct(Cv t(Regs t X))as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
intros i tab Lt T;apply Cover;[right;exists i;auto|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->exists r,Yq r=tab/\List.In r allrows).
{ intros off Io S;destruct(YYw off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybq x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.
Theorem Yf26 {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns b len:Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Y7 x bs tx msg fence first owns ->owns b len ->YGK x tx log b len ->Yerc x log b len.
Proof.
intros(prior&R&_)Rt O Sep.
exact(Yf25 x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(fun _=>False)R Rt O Sep ltac:(intros;contradiction)ltac:(intros;contradiction)).
Qed.
Lemma Yf27 {F}(x:state 64 F)log b len extra hp r:Yerb x log b len extra ->Yn x hp ->Ybi x hp r ->extra(Yq r) ->forall c k,YV r c k ->YU b len c k.
Proof.
intros(h&items&count&_&_&_&_&Gr&_&_&Cover)H R X.
apply Cover in X;apply in_map_iff in X as(q&Eq&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Ya9 x h hp q r Rq R Eq));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
End Qb97.
Module Qb98.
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
Import QaC QfJ Qas QT Qdv QU0 QAJ Qb4g QaE QdO Qng QQ Qb96 QN QaT Qco Qui Qb3 Qb4k Qab Qae QjN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YMT {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->YsU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->mapped last/\Yaw last/\YkR en last/\ Ycb en last bs tx msg fence first/\YJW en last log.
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
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(Ynr _ _ eq_refl)(conj(Ya4 en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw&Lw&Pw&Pass&Group).
pose proof(YerV en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfF journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YI _ _ _ _ B Mw)|].
destruct(Yf23 w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu&Pu) &Move&Step).
refine(conj Lu(conj(YpB en w u Pw Pu)(conj(Yfc en w u bs tx msg fence first Pass Move)_))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw&Keep).
assert(FitW:forall p,Yn w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0&_&_&_&Ptr&_&Lim&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw&Hw&Lhw&_).
unfold Yn in P;rewrite P in Hw;injection Hw as<-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu&Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.
Theorem Yf28 {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->YsU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->evaluate(Yh guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->Yaw z/\YkR en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(Y4H en z _ Run)as(last&W&_& ->).
destruct(YMT en last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live W)as(_&L&P&_).
exact(conj(Ycc last(empty_locals last)eq_refl L) (YpB en last _ P(Ynr _ _ eq_refl))).
Qed.
End Qb98.
Module Qb99.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaC Qb4k Qb97 Qui Qb0 QAJ QzJ Qaa Qao Qcy Qbu Qat Qae Qad.
Open Scope N_scope.
Import alignment.
Lemma Yf29 {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:Ysg x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YS bs pl rows n bo arr tx log builder fence first b len ->YGK x tx log b len.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Ob cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&Aq).
assert(q=r)by exact(Ya9 x hp h q r Rq R A).
subst q;exact(Aq b len c k Ob Seg).
Qed.
Lemma Yf2A {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first:YsU x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YJW x y log ->forall off,off+8<=176 ->Yl y msg off=Yl x msg off.
Proof.
intros Live Pass.
destruct(YerP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof L as(_&_&_&_&_&_&Rt&_).
set(len:=w2n first-w2n fence).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence len)by(right;split;reflexivity).
pose proof(Yf29 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O)as Sep.
pose proof(Yf25 x bs pl rows n bo arr tx log address builder msg fence first prior(YS bs pl rows n bo arr tx log builder fence first)fence len(fun _=>False)L Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&old&fresh&warm&Ptr&_&_&_&_&Lo&MsgEnd&First&_&_&_&_&_&_&_&Bounds).
destruct(Bounds _ _ O)as(B&Size&Fit).
assert(U:forall hp,Yn x hp ->w2n fence+len<=w2n hp).
{ intros hp P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Fit. }
destruct(Pass fence len _ B Size U G)as(_&Keep).
intros off Small;unfold Yl;apply Keep;unfold YC,len;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma Yf2B {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first child:YsU x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YkR x y ->YJW x y log ->YH child ->Ybh x child msg ->Ybh y child msg.
Proof.
intros Live(High&_)Pass(Scratch&End&_) (Ac&St).
change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->Y8(memory y)child off=Y8(memory x)child off).
{ intros off Small;unfold Y8;f_equal;apply High;change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Y8(memory y)msg off=Y8(memory x)msg off).
{ intros off Small;unfold Y8;f_equal.
exact(Yf2A x y bs pl rows n bo arr tx log address builder msg fence first Live Pass off Small). }
unfold Ybh;rewrite !C,!M by lia;auto.
Qed.
End Qb99.
Module Qb9A.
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
Import QaC QDO QP6 Qu3 QPq Qv8 Qbi QaK QaQ QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Lemma Yf2C {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Y7 s bs tx msg fence first(YHp(YS bs pl rows n bo arr tx log builder fence first)L).
Proof.
intros(hp&old&fresh&warm&Lay)Ext.
destruct(Ext hp old fresh warm Lay)as(G&Ne).
destruct Lay as(H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q&Q&Seg)]Sr;[exact(proj2(proj1 Gr r I)_ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q)) (fun E=>Ne q r Q I(eq_sym E))_ _ _ _ Seg Sr).
- intros b len[Own|(r&I&Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base&_&Str&Rep).
exact(YcI s hp _ _ _ _ Rep Base Str b len Seg).
Qed.
  Lemma Yf2D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall r b len a,List.In r L ->YV r b len ->YC b len a ->memory t a=memory s a) ->Y7 t bs tx msg fence first(YHp(YS bs pl rows n bo arr tx log builder fence first)L) ->Yu9 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h&prev&fresh0&warm0&Init)Ext H Pt Grow Dom Byte Keep(hq&o2&f2&w2&Hq&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_)ht old fresh warm Lay.
pose proof(Ydf s hp h H(proj1 Init))as Eq;subst h.
pose proof(Ydf t stop hq Pt Hq)as Eq;subst hq.
pose proof(Ydf t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(Yzk t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(Yzk t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(Yzk t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(YxQ s hp _ _ L(fun x I=>in_or_app _ _ _(or_introl I))G0)as Sub.
pose proof(Yly s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->Yav(YV r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J)b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
*exact(proj2 G r q I J Ne).
*intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold YU in*;lia.
*exact(Cross q r J I).
*exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J(Yq r)88(Yq q)88(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YU in Dis;rewrite E in Dis;lia.
Qed.
End Qb9A.
Module Qji.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QJ Qab QU QaR Qa4 FrameIterationWork QaX Qf3 QZ Qao Qas QaG Qcu QjD QfW Qk4 Qb0 QjM Qco Qdv QAJ QaH Qbq.
Open Scope N_scope.
  Definition Y5Z {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,Yaw s/\YbX bs tx log bo arr floor/\ YsU s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first/\ YH child/\Ybh s child msg.
  Definition Yf2E {F}(s:state 64 F)child:=~Y0X s \/Yl s child 160<>panSem.Word(n2w 0).
  Definition Yf2F {F}(ready mid:state 64 F)(rec child:word 64):Prop:=YD6 mid child/\ (forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\ spendable mid child<=spendable ready child.
Definition Yf2G {F}(start:state 64 F)(cut:N):Prop:=forall fin ready mid child rec,reached QG.entry_call start Qcu.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->reached Qcu.finish_body fin YcE ready ->Yj ready=Yj fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yl ready child 160=panSem.Word(n2w 0) ->YD6 ready child ->evaluate(YcE,ready)=(None,mid) ->cut<=clock mid ->Yf2F ready mid rec child.
  Definition YgY {F}(start:state 64 F)(cut:N):Prop:= (forall head pre child,reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->cut+1<=clock pre ->YF(dec_clock pre)child ->YD6(dec_clock pre)child) /\ (forall head pre site fin child,reached QG.entry_call start driver head ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->cut+1<=clock pre ->follows_route Yw7 YR(dec_clock pre)YmZ site ->Yj fin=Yj site ->reached QG.entry_call start Qcu.finish_body fin ->YF(dec_clock pre)child ->Yf2E(dec_clock pre)child ->Y5Z(dec_clock pre)child) /\ Yf2G start cut.
End Qji.
Module Qtl.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QN QT QJ Qw9 Qxr Qau.
Import alignment.
Import QQ Qad QaP Qac Qa8 Qae Qj1 Qab Qbh Qbi QAQ QaE Qng.
Import QOJ QaZ ProtectedGlobal.
Import QdO QOv.
Import QMx Qay3 Qay1 QMj QFL QII Qbu Qao QGU Qjm QFv QaQ Qba Qaxs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qmj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qbh Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qba Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Import QnJ.
Import QN QQ SiteTracker QJ Qw9 Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import Qv8 Qo7 QDD Qb0 Qbu Qao Qow QL7 QN QaE Qjm Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker QdO QOJ Qj1 Qac QAQ.
Import Qab Qau QaC Qbi QaQ QQ Qbh.
Import QOv QMx Qit QSM QaP QaT Qu3 QjN QCF QRz Qng QTH QAJ QMj QII QGU QFL Qxr Qw9.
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
Import QaC QfJ Qas QT Qdv QAJ QaE QdO Qng QQ QN QaT Qco Qui Qab Qae QjN QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaC Qui Qb0 QAJ Qao Qbu Qae Qad.
Import alignment.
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
Import QaC Qu3 Qv8 Qbi QaQ QN Qau Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import QZ Qac Qhf QbY Qab Qbh Qau Qfw QaE Qa8.
Import alignment.
Import QaC.
Import Qbi Qg7 ProtectedGlobal.
Import Qao Qjm Qbu QaQ QAQ QGU Qxr QaT QII QFL QMj QMx Qng QaE Qaxs Q7X Qb98 Qb99 Qb9A QkQ QfJ Qb0 QjM Qji.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yf2H {F}(u v:state 64 F)tx floor log buf address prior count(initial:word 64)child warm_floor a b:mapped u ->w2n tx+72<=w2n address ->w2n initial<=YbO ->Yn u warm_floor ->YH child ->FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->YQC u tx floor log buf address prior(w2n count) ->Yty u log(w2n initial)(Yw9 u tx address prior) ->Yfs u warm_floor child a b -> (forall en hp outer rows,Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)u) ->YnB u tx hp log buf outer rows ->Yq outer=address -> (forall ptr,Ygu rows ptr<->Ygu prior ptr) ->exists bs msg fence first owns,Y7 en bs tx msg fence first owns/\ (forall r,List.In r rows ->forall c n,YV r c n ->owns c n) /\ Y8(memory en)child 168=Y8(memory en)msg 152/\Y8(memory en)child 176=Y8(memory en)msg 160) ->evaluate(journal_body,u)=(None,v) ->Yfs v warm_floor child a b/\(forall x,w2n Yy<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner)Hist Warm Sites Run.
pose proof Dir as(_&_&_&_&H&Fit&J&_& (R&L&_) &_).
assert(At0:warm_floor=hp)by(unfold Yn in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(Yjm u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite<-Id in Ord;lia).
destruct(YeJW u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en&fin&out&T&K&Before&After&Branch).
pose proof(YeJh u u log(w2n count)(w2n initial)_ Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab&key&val&Tab0&Key0&Val0&Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(YeJR u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:YeJm u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:Yfs en warm_floor child a b)by exact(YdDI u en warm_floor child a b(f_equal(@memory _ _)Before)(f_equal(@memaddrs _ _)Before)(f_equal(@be _ _)Before)Warm).
assert(Lift:(Yfs fin warm_floor child a b/\ (forall x,w2n Yy<=w2n x ->memory fin x=memory en x)) ->Yfs v warm_floor child a b/\(forall x,w2n Yy<=w2n x ->memory v x=memory u x)).
{ intros(Rows&High);split.
- exact(YdDI fin v warm_floor child a b(f_equal(@memory _ _)After)(f_equal(@memaddrs _ _)After)(f_equal(@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At&Del)|(At&SetRun&V)].
all:assert(Known:Yw9 en tx(Yq outer)rows tab key); [destruct Allowed as[(off&Ix&Slot)|[Eq|Reg]]; [left;exists off;split;[exact Ix|];refine(YeKS u en tx log off tab _ _ _ Entry Slot); [pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qba.YbJ _ _ _ _ At)] |right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeKn en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeKk en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeKn en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeKk en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.
Lemma Yf2I {F}(x y:state 64 F)bs tx msg fence first owns i:Yj y=Yj(set_global journal_key(ValWord i)x) ->Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.
Proof.
intros Fr(hp&old&fresh&warm&H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with|-context[if ?c then _ else _]=>destruct c as[E|E]end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(YaV x base)specs items ->List.Forall2(YaV y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items((Ma&Ce) &W)All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold Yl in*;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold Yn in*.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(Yly x y hp hp _ _ Gr(N.le_refl _)Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.
  Theorem Yf2J {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:let builder:=BuilderKeyBuffer buf in mapped e ->Yaw e ->YbX bs tx log bo arr floor ->YsU e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YH child ->Ybh e child msg ->YD6 e child ->witer Qng.journal_guard journal_body e last ->YD6 last child/\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\ mapped last/\Yaw last/\Ybh last child msg/\ YsU last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml(h0&a&b&Room&Seed)W.
pose proof Live as(rn&prior&L&Rn&Cap&Dir&Hist&Rt&Own&Ext&Cv).
assert(Low:88<=w2n log/\88<=w2n tx/\w2n tx+72<=w2n address/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ YS bs pl rows n bo arr tx log builder fence first log YP).
{ destruct Bounds as(Before&After&Bo&Arr&_).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2&os2&fs2&ws2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1&os1&fs1&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow&TxLow&Ord&Before&After&Regs).
assert(Heads:forall w,witer Qng.journal_guard journal_body e w ->mapped w/\Yaw w/\(forall x,w2n Yy<=w2n x ->memory w x=memory e x) /\Ybh w child msg/\ YsU w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(YMT e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw&Lw&Pw&_&Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(Yf2B e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml)_)))).
exact(YebW e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer Qng.journal_guard journal_body e w ->Yfs w h child a b ->exists top,Yn w top/\Yfs w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_&_&_& (Ac&St) & (_&_&Lw&_&_&_&_&Rw&_&Ew&_)).
pose proof(Yf2C w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top&_&_&_&Ht&_);exists top;split;[exact Ht|].
exact(YyR w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer Qng.journal_guard journal_body e w ->exists h,Yfs w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h&R);destruct(Rebase w h Wi R)as(top&Ht&Rt0).
destruct(Heads w Wi)as(Mw&_&_&Lk&Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(YfF journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(YeY8 w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count&pr&Lw&Cw&Capw&Dw&Hw&Rw&_&Ew&Cvw).
destruct(Yaps w wv G Nz)as(snap&value&_&Found&Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(Yf2H(dec_clock w)u tx first log(n2w 0)address pr count count child top a b Mw Ord Capw Ht Fc Cw _ Dw Hw(YdDI w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0)_ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(YeXy(dec_clock w)bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_&_&_&_&Hn&_&_&_& (_&_&Rk&_) &_).
pose proof(Yf2C(dec_clock w)bs pl rows n bo arr tx log builder msg fence first _ Rw(Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(YHp(YS bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(Yau r=32))rws)).
split;[exact(Yf2I(dec_clock w)en bs tx msg fence first _ _ Fr G2)|split].
+intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h&R);destruct(Heads last W)as(Ml' &Ll&High&Lk&Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.
Lemma Yf2K {F}(x y:state 64 F)child:Yj y=Yj x ->Y5Z x child ->Y5Z y child.
Proof.
intros E(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Ycc x y E Links)(conj Bounds(conj(YeY8 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live) (conj Fc(Yox x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem Yf2L {F}(e last:state 64 F)child:mapped e ->Y5Z e child ->YD6 e child ->witer Qng.journal_guard journal_body e last ->YD6 last child/\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\Y5Z last child.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml)Seed W.
destruct(Yf2J e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R&High&_&Ll&Lk&Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End Qtl.
Module Qb9B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN QaA Qak QcG QfG.
Open Scope N_scope.
Import Parameters.
Import QG QBa.
Import lemmas.
Local Opaque evaluate Yi.
Import QdE Qdm Qaq QcF.
Lemma Yf2M {F}(s t:state 64 F)(P:state 64 F->Prop)lower:code s=Yi -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall q args x body ls rt v z,reached QdE.epilogue_call s q x ->YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->P call ->P z) ->evaluate(QdE.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached QdE.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkA _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdA _ _ _ _ _(fun x y v H=>YiD p eq_refl x y _ H)Body)as(mid&Choose&End);pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yj(set_locals(locals s)z)=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbM _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(YkA _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
End Qb9B.
Module Qb9C.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QZ QN Qw9 Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcN Qae QMU Qat QAQ QKX QFL.
  Lemma storage_only {F}(s:state 64 F)tx hp log buf outer rows:let xs:=List.filter(fun r=>bool_decide(Yau r=32))rows in YnB s tx hp log buf outer rows ->YnB s tx hp log buf outer xs/\ (forall ptr,Ygu xs ptr<->Ygu rows ptr).
Proof.
intros xs(Ts&Slot&Base&Al&H&Max&J&Cap& (Ro&Lo&Items&Ne) &ns&next&N1&N2&Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,Ygu xs ptr<->Ygu rows ptr).
{ intro ptr;split;intros(r&I&E&Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+intros r I;exact(Items r(Sub r I)).
+intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.
Theorem Yf2N {F}(s t:state 64 F)tx floor log buf address prior count hp stop:YQC s tx floor log buf address prior count ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall i off,w2n i<count ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off) -> (forall r,YaS s hp r -> (Yl s tx 32=Word(Yq r) \/Ygu prior(Yq r)) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YQC t tx floor log buf address prior count.
Proof.
intros(h&outer&rows&Reg&Grow&Id&Dir&Ptr&Keys&Inner)H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_& (_&Slot) &_&Al&P&Lim&_&_& (R&_&Items&_) &_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D&Eq).
set(xs:=List.filter(fun r=>bool_decide(Yau r=32))rows)in*.
assert(Key:forall r,YlN s log count hp r ->YlN t log count stop r).
{ intros r;apply(YM1 s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt[->| ->];apply Jc;lia.
- intros k(endp&A&B&C&Dk&E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(YeJG s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]A.
+exact(TxK a A).
+exact(Rows outer R(or_introl Slot)b len a Seg A).
+apply filter_In in I as(I&Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p&P&RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I&_);destruct(Inner r I)as(L&K);exact(conj L(Key r K)).
Qed.
End Qb9C.
Module Qvx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat QZ QT.
Open Scope N_scope.
Import QPR.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcy.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qng QaE Qw9 QzJ QbC Qb8f Qb9C QQ1 QDO QeG QcN Qaa Qb4f Qxr QFL QII QGU QaK.
Definition YbL {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=exists prior,(exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbO/\ YQC x tx floor log kbuf address prior(w2n rn) /\ Yty x log(w2n rn)(Yw9 x tx address prior) /\ Yam x bs pl rows n bo arr tx log builder msg fence first/\YuM x tx log/\ Yu9 x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p)) /\YTl lo prior.
  Theorem Yf2O {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall a,YC log YP a ->memory t a=memory s a) -> (Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yu9 t bs pl rows n bo arr tx log builder msg fence first L/\ forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et&Row).
assert(Txc:forall i,i+8<=72 ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply TxK;unfold YC;rewrite Yo by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt O;destruct(Yy9 log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yl;apply Keep.
unfold YC;rewrite Yo by lia;lia. }
assert(Member:forall off r,List.In off[16;32;48;64] ->Yl s tx off=Word(Yq r) ->YaS s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(YYw off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(Ya9 s hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(Yf2N s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto)Slot R)|left].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya9 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeXg s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.
Theorem Yf2P {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall a,YC log YP a ->memory t a=memory s a) -> (Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yu9 t bs pl rows n bo arr tx log builder msg fence first L/\ forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->Ykf t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(Yf2O s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End Qvx.
Module Qb9D.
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
Import QaC QbO Qb8P Qbl Qb2 Qas Qeu QkK Qo0 QZ Qel QcP QeG QQ Qbb Qbh QbG Qcy Qbi QaK QBU Qat Qau QAd Qae Qa8 QbC Qa0 QcA Qad.
Open Scope N_scope.
Theorem Yf2Q {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:mapped s ->YFL s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->List.Forall2(YaV t bs)(block_rows++[YaJ])os -> (forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->w2n tx+72<=ceiling ->List.Forall2(YaV s bs)(block_rows++[YaJ])os ->List.Forall2(YaV s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybi s hp r) -> (forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YFL t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(YtE s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(YtE s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yvw s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:YaD t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);destruct(Ydo s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yp8 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+exact BlockWord.
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yly s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDS s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
Import lemmas.
Import panLang.
Import Parameters.
  Theorem Yf2R {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->Yg0 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first top old fresh warm -> (forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YC b len a ->memory t a=memory s a) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bt&Tt&Wt&_).
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0&o&f&w&Ptr&_&_&_&_&_&_&_&_&_&O1&F1&W1&G1&U&Bounds).
assert(h0=hp)by(unfold Yn in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(YtE s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(YtE s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(YtE s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj(proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj(N.le_trans _ _ _ FH(proj1 Span))_)))))))).
destruct Post as(_&_&_&_&_&_&_&_&BG' &TG' &_).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _(conj U _))))))).
+exact(Yly s t hp top _ _ G1(proj1 Span)Dom Be LK).
+intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->Ybi s hp r)by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf2Q s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a(in_or_app _ _ _(or_introl I))Seg C).
+assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaD t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;destruct(Ydo s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YC in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya9 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybi t top r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(YtE t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YtE t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
Theorem Yf2S {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(Yf2R s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(YrX s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.
Lemma Yf2T {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(k:word 64)size:mapped s ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) -> (exists b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len/\ w2n b<=w2n k/\w2n k+size<=w2n b+len) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n k)size ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair(hp&old&fresh&warm&Lay)FL Arr Tx High Gap(b&len&R&Low&End)G D B W.
pose proof Lay as(H&A&Cap&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
refine(Yf2S s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm M Pair Lay _ A(conj(N.le_refl _)Cap)_ _ _ _ D B FL Arr Tx _ _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a[Bs|[T|[Msg|(r&c&l&I&Seg&Cell)]]];apply W;unfold YC in*;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold YU in Apart;lia.
Qed.
End Qb9D.
Module Qb9E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QZ QT QQ1 QDO Qvx Qb9C Qaa QaE Qw9 Qng QeG Qcy Qat Qau QcN.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Definition Yf2U {F}(s t:state 64 F)tx hp:=forall off r,List.In off[16;32;48;64] ->Yl s tx off=Word(Yq r) ->YaS s hp r ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Theorem Yf2V {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall a,YC log YP a ->memory t a=memory s a) ->Yu9 t bs pl rows n bo arr tx log builder msg fence first L ->Yf2U s t tx hp -> (forall r,List.In r L ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a) ->YbL t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply TxK;unfold YC;rewrite Yo by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt O;destruct(Yy9 log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yl;apply Keep.
unfold YC;rewrite Yo by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(Yf2N s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R[Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto)Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya9 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeXg s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.
End Qb9E.
Module Qb9F.
Import Base.
Import words.
Import panSem.
Import QDO QeG QaK QaC QbG Qbi Qau Qat Qa8.
Open Scope N_scope.
Theorem Yf2W {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:Ydd s hp(YS bs pl rows n bo arr tx log builder fence first)group ->List.In r group ->YV r b len ->w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base&_&Stride&Ready) &Sep).
pose proof(YcI s hp _ _ _ _ Ready Base Stride b len Seg)as(Low&Width&End).
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
pose proof(Sep(n2w 88)_ b len Prefix Seg)as Apart.
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.
Theorem Yf2X {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->List.In r(L++(old++fresh)++warm) ->YV r b len ->w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group&_).
eapply Yf2W;[exact Group|exact Member|exact Seg].
Qed.
Import QSD QKh Qae QcN.
Theorem Yf2Y {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs<=w2n log ->Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n bs<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Log Fp.
change(Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&Group&_).
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YC in*;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- pose proof(Yf2X s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y6e s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yq r) /\YaS s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb9F.
Module Qb9G.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ Qae QJ Qaf QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qat Qbl Qay Qaa QaT Qau Qhj QU QJ Qeg.
Import alignment.
Import Qb6R Q0X QaK.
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
Import QN QT QU QQ QaP Qaa Qh5 Qeg QJ Qaf QmM QG Qhl Qgv Qae Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import Qqz Qat QZG QZg QaN3 Qnx Qj7 QRi Qb6S QpS QDN QOm Qa0 Qag Qdh Qb6R Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Theorem Yf2Z {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yq src) ->Ya en(strlit "dst")(Yq dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaD s hp dst ->YhU s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->exists h a,w2n hp<=w2n h/\YhU t h owns bs ts arr old(o1++YdP dst a::o2) /\ YaD t h(YdP dst a) /\ forall b n x,YnU owns(old++o1++o2)b n ->YC b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaD en hp dst)by(change(YaD(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydd en hp owns(dst::rows)).
{ apply(YUL s en hp owns _ Fen);exact(YeX3 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yav(YDy bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,YDy bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Ydl;lia. }
destruct(YewP initial en fin hp owns(YDy bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(Yj t)=be(Yj s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YnU owns rows b n ->YC b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YJ _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yj t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yap _ _(proj1 union_keeps_records)(union_body,en)(YJ _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++YdP dst a::o2).
assert(InEq2:forall x,List.In x(YdP dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yn t h)by(change(Yn(Yj t)h);rewrite Ft;exact Hf).
assert(ReadyT:YaD t h(YdP dst a))by(change(YaD(Yj t)h(YdP dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YewT s t bs _ old old);[|exact Bind|apply YewU].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yl;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YewL spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
assert(Cell:Yl t ts(record_offset spec)=Word(Yq q)).
{ unfold Yl in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YDe spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(YdP dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:YaD s hp r)by exact(ReadyOld r I).
destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeX3 t h owns _ _ InEq2);exact(YUL fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qb9G.
Module Qb9H.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ QbY Qab Qiz QN QT QaX Qxb.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QaL QaT Qau QU QJ Qeg.
Import alignment.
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
Import QN QT QU QaP Qh5 Qeg Qbe QJ QmM Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoj QZ.
Import Qj7 Qa8 Qau QaT QaX QJ QeM Qe2 QaL QaDv QsX Qil Qa1.
Open Scope N_scope.
Local Opaque Yi guestAst.
  Definition Y8c {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=exists count order nodes,Yao s tab 24 count/\Yao s tab 48 order/\Yao s tab 40 nodes/\ forall j,w2n j<w2n count ->exists i v,memory s(YfR order j)=panSem.Word i/\ memory s(Yb1 nodes i(n2w 8))=panSem.Word v/\P v.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Opaque evaluate.
Lemma loaded_word {F}(s:state 64 F)e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite M in L;injection L as<-;reflexivity|discriminate L].
Qed.
Theorem Yf2a {F} (s t:state 64 F)tab nodes ord index leaf w ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 40 nodes ->Yao s tab 48 ord ->memory s(YfR ord index)=Word leaf ->memory s(Yb1 nodes leaf(n2w 8))=Word w ->evaluate(Ybl8,s)=(Some(panSem.Return ret),t) ->exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I[ND NC]O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One Ybl9)=Some vl)in L.
pose proof(YblA _ _ _ _ _ T I O Cell vl L)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s)))in*.
assert(Ta:Ya a(strlit "t")tab)by(do 3(apply Yat;[discriminate|]);exact T).
assert(La:Ya a(strlit "leaf")leaf)by(do 2(apply Yat;[discriminate|]);apply YaT).
assert(A:eval a(Op Add[Ye3 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]) =Some(ValWord(Yb1 nodes leaf(n2w 8)))).
{ cbn[eval extra.OPT_MMAP];rewrite(Ydt a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(Yb1 nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[Ye3 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v)in V.
pose proof(loaded_word a _ _ w v A Val V)as ->.
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
eexists;reflexivity.
Qed.
  Lemma Yf2b {F}(s t:state 64 F)tab P:memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->Y8c s tab P ->Y8c t tab P.
Proof.
intros D Mem(count&order&nodes& (CD&CC) & (OD&OC) & (ND&NC) &Each).
exists count,order,nodes;unfold Yao,Yl in*;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i&v&A&B&Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qb9H.
Module Qb9I.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ Qaf QY QbY Qab Qiz QN QT QaX Qxb.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QaT Qau QJ QeX Qf9 Qeg.
Import alignment.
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
Import QN QT QaP Qh5 Qeg QJ Qaf QmM Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 QZ.
Import Qj7 QpS Qa8 Qau QaT QaX QJ Qw1.
Open Scope N_scope.
Import Qar4 QH8 Qav Qaws QeX QBA.
Local Opaque Yi guestAst.
  Definition Yf2c(p:prog 64):=match p with|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer") |_=>false end.
Example storage_local_checks:forallb(YaF Yf2c Ydzg)(functions guestAst)=true/\ local_path_check(strlit "outer")Ydzg storage_loop=true/\local_path_check(strlit "bouter")Ydzg storage_loop=true/\ Yf2c storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=YRY.
Proof. reflexivity. Qed.
Definition Yf2d:exp 64:=match YtJ with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf2e:exp 64:=match YewY YtJ with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf2f:exp 64:=match YewY(YewY YtJ)with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf2g:exp 64:=match YewY(YewY(YewY YtJ))with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example storage_declarations:YtJ=Dec(strlit "outer")One Yf2d(Dec(strlit "bouter")One Yf2e(Dec(strlit "cap")One Yf2f(Dec(strlit "i")One Yf2g storage_seq))) /\ Yf2d=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\ Yf2e=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yf2h {F}(s4 s:state 64 F)k:code s4=Yi ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed&Lo&Lb&Mark).
destruct K as[-> | ->].
- exact(Ybkn Yf2c Ydzg _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(Ybkn Yf2c Ydzg _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.
  Theorem Yf2i {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop)ret:code start=Yi ->reached root start YtJ y -> (forall o b,eval y Yf2d=Some o ->eval y Yf2e=Some b ->P o b(Yj y) /\ forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYG r ->P o b(Yj s) ->P o b(Yj t)) ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(Yj z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_&Sq&Sl&Se).
destruct storage_declarations as(S1&_&_).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1&l1&O1&_&R1&E1& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2&l2&O2&_&R2&E2& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3&l3&_&_&R3&E3& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4&l4&_&_&R4&E4& ->).
assert(Ob:eval y Yf2e=Some v2)by(rewrite<-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py&Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y))))in*.
assert(C4:code s4=Yi)by exact(YJ _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:YGQ storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(reached_trans _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(Yf2h s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(Yf2h s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(Ybkl storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite<-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(Yj u));exact(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py).
- pose proof(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _<-.
exact Pu.
Qed.
Lemma Yf2j {F}(s:state 64 F)g base w:FLOOKUP(globals s)g=Some(ValWord base) ->eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->Yl s base 32=panSem.Word w.
Proof.
intros G Read;apply(YmF s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
  End Qb9I.
Module Qb9J.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ QbY Qab Qiz QN QT QaX Qxb.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 Qaj QcZ QaT Qau QU QJ Qf9 Qeg.
Import alignment.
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
Import QN QT QU Qaj QcZ QaP Qh5 Qeg QJ QmM Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7.
Import Qj7 Qa8 Qau QaT QaX QJ QaDv.
Open Scope N_scope.
Import Qb9H Qaws Qawp Qf9 QJ QcZ Qab QaDv.
Local Opaque Yi guestAst evaluate.
Example item_read_only:Ymw no_reads(Yh guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma item_result {F}(s t:state 64 F)tab index P ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Y8c s tab P ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w] /\P w.
Proof.
intros T I(count&order&nodes&C&O&N&Each)Run.
destruct(YblE s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf2a s t tab nodes order index leaf w _ T I N O Cell Val Tail)as(k& ->).
exists k,w;split;[reflexivity|exact Pw].
Qed.
  Lemma Yf2k {F}(u z:state 64 F)r:evaluate(YeGd,u)=(r,z) ->YYG r ->Yj z=Yj u \/exists w r1 z1,eval u YeGc=Some(ValWord w) /\w<>n2w 0/\ evaluate(YGH,u)=(r1,z1) /\YYG r1/\Yj z=Yj z1.
Proof.
intros E N;unfold YeGd in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If YeGc YGH Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u YeGc)as[[[w]| | ]|]eqn:G;try solve[injection B as<- <-;injection E as<- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as<- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[reflexivity|exact(False_ind _ N)].
Qed.
Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.
  End Qb9J.
Module Qb9K.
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
Import Qa8 Qau QaK Qbi QaL QT QU QN Qhl Qab QaT QJ Qat Qaa Qaf.
Import QIz Qeg Qawp.
Import QwA SiteTracker.
Import Permutation.
Import Qaws QeM Qe2 QZ.
Import lemmas.
Import Qb9H Qb9I Qb9J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yf2l {F}(s t:state 64 F)hp r P:Y8c s(Yq r)P ->Ybi t hp r ->memaddrs t=memaddrs s -> (forall b n a,YV r b n ->YC b n a ->memory t a=memory s a) ->Y8c t(Yq r)P.
Proof.
intros(count&order&nodes&C&O&N&Each)(Base&W&Wide&Rep)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=Yc5 a)in*.
pose proof(YcI t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min&_&_&_&End&pos&next&live&slots&Lay&_&_&_&Next&Live&Shape).
destruct Lay as((Head&NodeEnd&OrderEnd) &_&_&Pc&_&_&_&_&Nd&Count&Ord).
assert(Slot:forall off v,off<=48 ->Yao s(Yq r)off v ->Yao t(Yq r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl in*;rewrite<-V;apply(Keep(Yq r)88);[left;auto|]].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia)C)as Ct;pose proof(Slot 48 _ ltac:(lia)O)as Ot;pose proof(Slot 40 _ ltac:(lia)N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty&_)|(_&root&tag&Index&_)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_&_&_&_&_&_&_&_&Rows);destruct(Rows j I)as(i&Select&L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0&v&Get&Val&Pv).
assert(OrdKeep:memory t(YfR(array_order a)j)=memory s(YfR(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold YC,YfR;fold a;rewrite<-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as<-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite<-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YC;fold a;rewrite(Ysb _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8||idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Import Qor Qp0 Qsj Qabn Qdj QaDv QIz Qaws Qawp Qf9 QcZ Qab QwA Qw1.
  Lemma Yf2m {F}(s t:state 64 F)tab index keys stride P ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yao s tab 32 keys ->Yao s tab 8 stride ->Y8c s tab P ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w/\YiE s tab key.
Proof.
intros T I K S(count&order&nodes&C&O&N&Each)Run.
destruct(YblE s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf2a s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k& ->).
destruct(YblB s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v&Ev).
injection Ev as ->_.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.
  Lemma Yf2n {F}(s:state 64 F)hp r P:YaD s hp r ->YhN s(Yq r)(n2w(Yau r)*n2w 8)%w P ->YpS s(Yq r)P.
Proof.
intros(_&_&_&Cont)(nodes&next' &N40&N64&Alloc).
destruct Cont as(_&_&_&_&_& [(_&_&Empty)|(pos&next&RR&_)]);[left;exact Empty|right].
pose proof RR as((Lay&Head) &_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_&Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as<-.
apply(Ybmn _ _ _ _ _ _ _ _ _ _ P RR).
rewrite<-word_mul_n2w;exact Alloc.
Qed.
  Definition Y3L(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qau.Yq q=v/\Yau q=32.
Definition YG1 {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qau.Yq q=v/\Yau q=32/\YaD s hp q.
Definition Yf2o {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=exists h old others(Src:word 64->Prop)bw ow,YhU s h owns bs ts arr old others/\ b=ValWord bw/\Yl s bs 32=panSem.Word bw/\o=ValWord ow/\Yl s ts 32=panSem.Word ow/\ (forall v,Src v ->Y3L others v/\v<>ow) /\ YhN s bw(n2w 20*n2w 8)%w(fun v=>YG1 s h others v/\~Src v/\v<>ow) /\ Y8c s ow Src/\(forall r,List.In r old ->Yq r=bw ->YDw s r).
Definition YJE {F} owns bs ts arr o b(s:state 64 F):=exists x,Yj x=Yj s/\Yf2o owns bs ts arr o b x.
Lemma Yf2p {F} owns bs ts arr o b(s t:state 64 F):Yj t=Yj s ->YJE owns bs ts arr o b(Yj s) ->YJE owns bs ts arr o b(Yj t).
Proof. intros E(x&Fx&I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.
  Definition Yf2q {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=exists x h old others(Src:word 64->Prop)bw ow,Yj x=Yj s/\YhU x h owns bs ts arr old others/\ b=ValWord bw/\Yl x bs 32=panSem.Word bw/\o=ValWord ow/\Yl x ts 32=panSem.Word ow/\ (forall v,Src v ->Y3L others v/\v<>ow) /\ YhN x bw(n2w 20*n2w 8)%w(fun v=>YG1 x h others v/\~Src v/\v<>ow) /\ Y8c x ow Src/\(forall r,List.In r old ->Yq r=bw ->YDw x r) /\ Src src/\YiE x ow key.
Lemma Yf2r {F}(s:state 64 F)hp r:Ybi s hp r ->exists keys stride,Yao s(Yq r)32 keys/\Yao s(Yq r)8 stride.
Proof.
intros(_&_&_&Rep);destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&S8&S32&_&_&_);do 2 eexists;exact(conj S32 S8).
Qed.
  Lemma Yf2s {F}(s:state 64 F)h owns bs ts arr old others ow:YhU s h owns bs ts arr old others ->Yl s ts 32=panSem.Word ow ->exists q,List.In q others/\Yq q=ow/\Ybi s h q.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&_&Tx&_& (Items&_) &_).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q&In& ((_&Slot) &_)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.
Lemma Yf2t {F}(x y:state 64 F):Yj x=Yj y ->memaddrs y=memaddrs x/\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.
Lemma slot_same {F}(x y:state 64 F)tab off v:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yao x tab off v ->Yao y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold Yl in*;rewrite M;exact C]. Qed.
Lemma Yf2u {F}(x y:state 64 F)tab key:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YiE x tab key ->YiE y tab key.
Proof.
intros D M(i&count&keys&stride&ord&leaf&C&L&K&S&O&Cell&E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.
  Theorem Yf2v {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:code start=Yi -> (forall u v r flag key src,reached root start YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->YJE owns bs ts arr o b(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYG r ->YJE owns bs ts arr o b(Yj s) ->YJE owns bs ts arr o b(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YJ _ _ C0 _ _ R)as C.
unfold YRY in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeGe s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGd,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yj u0=Yj en)by exact(YCb(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9J.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGd u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yj z'=Yj u ->YJE owns bs ts arr o b(Yj z')).
{ intros z' Fz;apply(Yf2p _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yf2k u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [change(YJE owns bs ts arr o b(Yj z));exact(Back z Fz)|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2t x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2s x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf2r x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y8c en ow Src)by exact(Yf2b x0 en ow Src Dm Mm Iv).
destruct(Yf2m en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGc eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YGH u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YGH panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YJE owns bs ts arr o b(Yj z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9J.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf2t en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2u en x0 _ _ Dx Mx Krow)].
Qed.
  Lemma YYB {F}(s t:state 64 F)hp r:YaD s hp r ->YDw s r ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YV r b n ->YC b n a ->memory t a=memory s a) ->YDw t r.
Proof.
intros(Base&W&Wide&Cont)L Dom Byte Keep.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Head:w2n(Yq r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay&_&_)|(pos' &next' & ((Lay&_) &_) &_)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos&next&live&tag&slots&root&P&Lr)].
- left;unfold Yep,Yl in*;rewrite<-Empty;apply(Keep(Yq r)88);[left;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(Yd5k s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qb9K.
Module Qb9L.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ Qae QJ Qaf QQ QbY Qab Qiz QHL Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qat Qbl Qay QaL Qaa QaT Qau Qhj QU QJ Qf9 Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QU QQ QaP Qaa Qh5 Qeg Qbe QJ Qaf QmM QG Qhl Qgv Qes Qae Qj7 Qab.
Import alignment.
Import QnD Qh7 Ql0 Qoi Qoj QZ QaL.
Import QaZ Qqz Qat QwA Qyr QZG QZg QaN3 Qnx Qj7 QRi QpS QbC QDN Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9K Qawp Q5J Q0V Qyr QwA Qf9 QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Lemma Yf2w {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->body=Yp9/\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\ FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfD a(eq_sym H))as[bw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfD k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.
Import Qor Qes Qbe Qe2 Qae.
  Lemma Y4e {F}(s t:state 64 F)hp r bits P:YaD s hp r ->YhN s(Yq r)bits P ->memaddrs t=memaddrs s -> (forall b n a,YV r b n ->YC b n a ->memory t a=memory s a) ->YhN t(Yq r)bits P.
Proof.
intros(Base&W&Wide&Cont)(nodes&nx&N40&N64&Alloc)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=Yc5 a)in*.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Ranges:YmX(Yq r)(array_nodes a)(array_order a)cap/\ exists next,Ydj s(Yq r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1/\ Yao s(Yq r)40(array_nodes a)).
{ destruct Shape as[(Lay&Hd&_)|(pos&next& ((Lay&Hd) &_) &Nx&_)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns. }
destruct Ranges as((Head&NodeEnd&OrderEnd) &next&Hd&Nx&Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_&Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as<-.
assert(Slot:forall off v,off+8<=88 ->Yao s(Yq r)off v ->Yao t(Yq r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl in*;rewrite<-V;apply(Keep(Yq r)88);[left;auto|]].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->memory t(Yb1(array_nodes a)i(n2w off))=memory s(Yb1(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YC;rewrite(Ysb _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia)N40)|split;[exact(Slot 64 _ ltac:(lia)N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold YfQ in*; [rewrite<-NodeKeep by lia;exact L24|rewrite<-NodeKeep by lia;exact L8].
Qed.
Lemma Ysp {F}(s t:state 64 F)hp h q:YaD s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YV q b n ->YC b n a ->memory t a=memory s a) ->YaD t h q.
Proof.
intros(Base&W&Wide&Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf8 s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.
  Lemma YX0 {F}(s:state 64 F)h owns bs ts arr old others bw:YhU s h owns bs ts arr old others ->Yl s bs 32=panSem.Word bw ->exists rb,List.In rb old/\Yq rb=bw/\Yau rb=20/\YaD s h rb.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybq s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> & ((_&Slot) &Bytes&_)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.
Lemma Yf2x {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->body=union_body/\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\ FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfD a(eq_sym H))as[dw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfD k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.
Lemma Yf2y {F}(x y:state 64 F)tab P:Yj x=Yj y ->YpS x tab P ->YpS y tab P.
Proof. intros E O;change(YpS(Yj y)tab P);rewrite<-E;exact O. Qed.
Lemma YVQ {F}(s:state 64 F)tab bits(P Q:word 64->Prop): (forall v,P v ->Q v) ->YhN s tab bits P ->YhN s tab bits Q.
Proof. intros PQ(nodes&next&N&X&A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.
Lemma Yf2z(o1 o2:list table_instance)q a q':List.In q'(o1++q::o2) -> (q'=q/\List.In(YdP q a)(o1++YdP q a::o2)) \/(q'<>q/\List.In q'(o1++o2) /\List.In q'(o1++YdP q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.
Lemma Yf30 {F}(x:state 64 F)k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma Y1B {F}(x:state 64 F)k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.
Lemma Yf31 {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:YhU s hp owns bs ts arr old others ->owns base len ->off+8<=len -> (forall b n x,YnU owns rows b n ->YC b n x ->memory t x=memory s x) ->Yl t base off=Yl s base off.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&Bounds&_)O Small Keep.
destruct(Bounds base len O)as(Lo&_&Up).
unfold Yl;apply(Keep base len);[left;exact O|].
unfold YC;rewrite Yo by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.
  Import QlP.
Definition Yf32 {F}(initial:state 64 F)owns bs ts arr o b:=forall u2 v2 r2 flag key src,reached QG.entry_call initial Y0G u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->eval u2 YJw=Some(ValWord(n2w 1)) ->evaluate(Y0G,u2)=(r2,v2) ->YYG r2 ->Yf2q owns bs ts arr o b key src(Yj u2) ->YJE owns bs ts arr o b(Yj v2) /\Ycd owns(Yj u2)(Yj v2).
Theorem Yf33 {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf32 initial owns bs ts arr o b ->forall u v r flag key src,reached QG.entry_call initial YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->YJE owns bs ts arr o b(Yj v) /\Ycd owns(Yj u)(Yj v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(YJ _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YGH in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf2w u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(Yp9,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Y5G u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YIh m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(Y5G,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial Y5G u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yj g0=Yj eg)by exact(Ywu eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial Y0G u2)by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))Y0G u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Y5G in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))))) (Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with Y0G in Cont.
destruct(evaluate(Y0G,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(YJE owns bs ts arr o b(Yj z2) /\Ycd owns(Yj u)(Yj z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y1B by congruence;rewrite Y1B by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y1B by discriminate;apply Yf30. }
assert(G:eval u2 YJw=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YJw;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{   assert(Back:Yj u=Yj u2)by(change(Yj u=Yj g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yj u=Yj g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold Y0G in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YJw Y3H Y1u,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Y1u in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf30;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial YbmV u3)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YJ _ _(proj1 M)_ _ Ru3).
unfold YbmV in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf2x u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in*.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YJE owns bs ts arr o b(Yj fin) /\Ycd owns(Yj u)(Yj fin)).
assert(Ren:reached QG.entry_call initial union_body en2)by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yj u3=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx0:Yj en2=Yj x0)by(rewrite Fx;change(Yj u3=Yj u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:YpS x0 bw P).
{ pose proof(Yf2n x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:YpS eg bw P)by(apply(Yf2y x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YLR eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YNR eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf30 in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y1B by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yq qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yq q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(Yf2Z initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq T Run2)as(h' &a&Grow&T2&Ready2&Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&OB&OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++YdP q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(Yf31 x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia)Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(Yf31 x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' &Iq' &A' &B') &Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(Yf2z o1 o2 q a q' Iq')as[(-> &I2)|(_&_&I2)].
- exists(YdP q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(YVQ fin bw _ P);[|rewrite<-Arb;apply(Y4e x0 fin h rb _ P Rrb); [rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' &Iq' &A' &B' &R') &NS&NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(Yf2z o1 o2 q a q' Iq')as[(-> &I2)|(_&I1&I2)].
- exists(YdP q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(Ysp x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_&_&_&_&_&_&_&ReadyOld&_).
split;[|intros r' Ir Ar;apply(YYB x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(Yf2s fin h' owns bs ts arr old _ ow T2 ltac:(rewrite(Yf31 x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co))as(qt&Iqt&Aqt&Rqt).
rewrite<-Aqt;apply(Yf2l x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite<-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.
Theorem Yf34 {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf32 initial owns bs ts arr o b ->forall u v r flag key src,reached QG.entry_call initial YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->YJE owns bs ts arr o b(Yj v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(Yf33 initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qb9L.
Module Qb9M.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ Qae QJ Qaf QQ Qac QbY Qab Qiz QHL Qay Qhj QN QT QaX Qxb QG Qbk.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qcw Qat Qbh Qbl Qay Qaa QaT Qau Qhj QU QJ Qf9 Qeg.
Import alignment.
Import Qb6R Q0X QaK.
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
Import QN QT QU QQ QaP Qaa Qh5 Qeg Qbe QJ Qaf QmM QG Qhl Qgv Qae Qj7 Qab.
Import alignment.
Import QnD Qh7 Ql0 Qoi Qoj QZ.
Import Qbk QaZ Qqz Qat Qcw QwA Qyr QZG QZg QaN3 Qnx Qj7 QRi Qb6S QpS QbC QDN QOm Qa0 Qag Qa7 Qdh Qb6R Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9J Qb9K Qawp Q5J Q0V Qyr QwA Qf9 QbL Qawn Qawm QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qawo QaEf Qbk Qag Qawl.
Import Permutation.
Example new_keeps_records:keeps_key(strlit "ts")YewR(Yh guestFn_htab_new)=true/\ keeps_key(strlit "bs")Ydx(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yf35 {F}(s:state 64 F)hp owns bs ts arr old others:YhU s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybq s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> &_).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base&_&Wide&Cont).
destruct(YhM s hp _ _ _ _ Cont Base Wide(Yq rb)88 ltac:(left;auto))as(_&_&Up);lia.
Qed.
  Theorem alloc_step {F}(s t:state 64 F)hp owns bs ts arr old others:mapped s ->YhU s hp owns bs ts arr old others ->evaluate(YQj,s)=(None,t) ->exists top dst,w2n hp+88<=w2n top/\YhU t top owns bs ts arr old(dst::others) /\ FLOOKUP(locals t)(strlit "binner")=Some(ValWord(Yq dst)) /\Yq dst=hp/\Yau dst=32/\ YaD t top dst/\(forall r,List.In r(old++others) ->Yq r<>hp) /\ (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ (forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Run.
pose proof(Yf35 s hp owns bs ts arr old others T)as Base.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
set(owns':=fun b n=>owns b n \/YDy bs arr b n).
assert(Grp':Ydd s hp owns'(old++others))by exact(proj2(YewN s hp owns(YDy bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold Ydl;lia]).
destruct(YeGX s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)as(top&dst&Ht&At&Range&Hw&Adr&Bd&Sd&Rd&Ne&Grp2).
destruct(Ydi s t(Some(strlit "binner"))_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGO _ _ _ _ _ _ D Lookup)as(-> &_).
set(en:=set_locals ls(dec_clock s))in*.
assert(Men:mapped en)by exact M.
assert(Hen:Yn en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Ybnd en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(Yj t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(Yj t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(Yj t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(Yap _ _(proj1 block_pointer_after_init)(Yh guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(Yap _ _(proj1 union_keeps_records)(Yh guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yl;apply Below.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[YE9];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(YewN t top owns(YDy bs arr)_)Grp2)as(G1&G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YewT s t bs _ old old);[|exact Bind|apply YewU].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(YewL spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(YDe spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B&W&Wide&Cont).
apply(Ysp s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(YhM s hp _ _ _ _ Cont B Wide b n Seg)as(_&_&Up).
unfold YC in Cw;lia. }
split.
{ apply(YeX3 t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite<-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r&Ar&Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite<-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Import Q83 QNZ Qb0o QIz QcN Qd6 Qsj Qbi QGk Qor Qbe Qawk QoK Qcw.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Example set_keeps_records:keeps_key(strlit "ts")YewR set_body=true/\keeps_key(strlit "bs")Ydx set_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma nodup_app_apart {A B}(f:A->B)l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.
Lemma Yf36 {F}(x y:state 64 F)tab bits P:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YhN x tab bits P ->YhN y tab bits P.
Proof.
intros D Mm(nodes&next&N&X&A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold YfQ in*;rewrite<-Mm;assumption.
Qed.
  Theorem Yf37 {F}(w en fin:state 64 F)top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):mapped en ->Yj en=Yj w ->YhU w top owns bs ts arr(pre++rb::post)others ->YDw w rb ->YhN w(Yq rb)(n2w 20*n2w 8)%w Q ->Q value ->Yau rb=20 ->List.In qt others ->Yau qt=20 ->YiE w(Yq qt)key ->Ya en(strlit "t")(Yq rb) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->exists stop new,w2n top<=w2n stop/\YhU fin stop owns bs ts arr(pre++YdP rb new::post)others/\ YDw fin(YdP rb new) /\YhN fin(Yq rb)(n2w 20*n2w 8)%w Q/\ (forall b n x,YnU owns(pre++post++others)b n ->YC b n x ->memory fin x=memory w x) /\ memaddrs fin=memaddrs w/\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Tp&OB&OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:Yn en top)by(change(Yn(Yj en)top);rewrite Fen;exact H).
assert(ReadyRb:YaD en top rb).
{ change(YaD(Yj en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydd en top owns(rb::rows)).
{ apply(YUL w en top owns _ Fen);exact(YeX3 w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->Yav(YDy bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yq rb<>Yq q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,YDy bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold Ydl;lia. }
assert(Rqt:Ybi w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(YeGL w top qt key Rqt Key)as(Fit&Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,YcM key(Yau rb)cell ->exists b n,YnU owns rows b n/\YC b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b&n&Seg&Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(YewO en fin top owns(YDy bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)as(stop&new&Hf&Af&Range&_&Rd2&Grp2&Gap2&Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YnU owns rows b n ->YC b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
  assert(Trunc:YaS en top rb).
{ apply(Yij w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_&_&_&_&_&_&_&_&Shape);rewrite<-Brb.
destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];destruct Lay as(_&_&_&_&S&_);exact S. }
assert(RQ:YpV(Yq rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb)) (array_order(table_arrays_at rb))(Yc5(table_arrays_at rb))(Qau.table_stride rb)key 20).
{ apply YbmE;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b&n&Seg&Cw).
destruct Rqt as(B&_&Wide&Rc).
destruct(YcI w top _ _ _ _ Rc B Wide b n Seg)as(_&_&Up);unfold YC in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b&n&Seg& (Lo&Up)).
assert(Ne:Yq rb<>Yq qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold YbmC,YwA in Reg.
destruct Reg as[R|[R|[R|R]]];apply R; [destruct(Ap b n(Yq rb)88 Seg ltac:(left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:YhN en(Yq rb)(n2w(Yau rb)*n2w 8)%w Q)by(rewrite Brb;exact(Yf36 w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(YeIU en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ)M Ht Hk Hv Qv OwnE Run)as(TR&Own2).
assert(LinkedT:YDw fin(YdP rb new)).
{ destruct TR as[(Rr&L)|(nodes&order&stop' &_&_& (Rr&L))]; [rewrite(Yebx fin stop top(YdP rb new)rb Rd2 Rr eq_refl);exact L|rewrite(Yebx fin stop stop'(YdP rb new)_ Rd2 Rr eq_refl);exact L]. }
  assert(Slot:forall base len off',owns base len ->off'+8<=len ->Yl fin base off'=Yl w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yl;apply(Keep base len);[left;exact O|].
unfold YC;rewrite Yo by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(Yap _ _(proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(Yap _ _(proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++YdP rb new::post).
assert(InEq2:forall x,List.In x(YdP rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite<-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YewT w fin bs _(pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(YewL spec I))].
- unfold old';apply List.Forall2_app;[apply YewU|constructor;[repeat split|apply YewU]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(YDe spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[|exact Rd2|].
all:apply(Ysp w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeX3 fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Import QayE.
Example htab_set_decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yf38 {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->body=set_body/\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\ FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\ FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_;_] [_;_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfD a(eq_sym H))as[tw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfD k(eq_sym H))as[kw ->]end.
match goal with H:snd(_,One)=shape_of c|- _=>destruct(YfD c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.
Lemma Yf39 {F}(x y:state 64 F)h owns bs ts arr old others:Yj x=Yj y ->YhU x h owns bs ts arr old others ->YhU y h owns bs ts arr old others.
Proof.
intros E(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&Rest).
destruct(Yf2t x y E)as(Dm&Mm).
split;[change(Yn(Yj y)h);rewrite<-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(Yj y))(strlit "bs")=Some(ValWord bs));rewrite<-E;exact Bs.
- change(FLOOKUP(globals(Yj y))(strlit "ts")=Some(ValWord ts));rewrite<-E;exact Ts.
- apply(List.Forall2_impl(R1:=YaV x bs));[|exact Bind].
intros spec r(Sl&Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q&Iq&Sl&Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(YUL x y h owns _(eq_sym E)Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.
Lemma Yf3A {F}(s t:state 64 F)d f args r:evaluate(Call(Some(d,None))f args,s)=(r,t) ->YYG r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as<- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];try solve[injection E as<- <-;first[exact(False_ind _ N)|reflexivity]];destruct d as[[[]k]|];repeat match type of E with context[if ?c then _ else _]=>destruct c end;injection E as<- <-;first[exact(False_ind _ N)|reflexivity].
Qed.
Lemma Yf3B {A B}(f:A->B)pre x post rest r:List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite<-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.
Example miss_names:Y3H=Seq YQj YeGQ.
Proof. reflexivity. Qed.
Import QlP.
Theorem miss_arm {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf32 initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(YJ _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb9J.one_nonzero X)|reflexivity]).
unfold Y0G in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YJw Y3H Y1u,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YQj,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3A u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3A w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YJw Y3H Y1u)u2)by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Y3H u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Y3H Y1u u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YQj u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeGQ w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial YbmV w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf2t x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf39 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcI x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YC in Cw;lia. }
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybi x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGQ in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf38 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YG1 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:YhN w1(Yq rb)(n2w 20*n2w 8)%w Q).
{ apply(YVQ w1 _ _ P Q);[|apply(Y4e x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysp x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiE w1(Yq qt)key)by(apply(YeGN x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YDw w1 rb)by exact(YYB x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf37 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
  set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yi)by exact(YJ _ _(proj1 M)_ _ Runion).
unfold YbmV in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf2x w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in*.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YJE owns bs ts arr o b(Yj fu) /\Ycd owns(Yj u2)(Yj fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++YdP rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaD fs stop dst).
{ apply(Ysp w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Yf2Z initial fs eu fu fu stop owns bs ts arr old' []dst others qs rv2 M Ren eq_refl eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)as(h3&a3&G3&T3&Ready3&Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->YV q c n ->YC c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(YdP rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_&_&_&_&_&_&_&ReadyOld2&_).
assert(Rrb2:YaD fs stop(YdP rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,YV(YdP rb new)c n ->YC c n a ->memory fu a=memory fs a)by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL&_&BU).
pose proof(Bounds ts 72 OT)as(TL&_&TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_&_&HiB);unfold YC in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(YdP dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(Yf31 fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(Yf31 w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold Yl;rewrite K1;[exact Cb|rewrite Yo by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(Yf31 fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(Yf31 w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold Yl;rewrite K1;[exact Co|rewrite Yo by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q&Iq&Aq&Bq) &Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(YVQ fu _ _ Q).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+exists(YdP dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysp fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
*apply(Ysp w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
*intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite<-Arb;change(YhN fu(Yq(YdP rb new))(n2w 20*n2w 8)%w Q).
exact(Y4e fs fu stop(YdP rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_&_&_&_&_&_&_&_&Grp3&_).
rewrite<-Aqt;apply(Yf2l x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf3B Yq pre(YdP rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(YYB fs fu stop(YdP rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf3B Yq pre(YdP rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qb9M.
Module Qb9N.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ QJ QbY Qab Qiz Qay Qhj QN QT QaX Qxb.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qbl Qay QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QaP Qh5 Qeg QJ QmM Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import Qqz QwA QZG QZg QaN3 Qnx Qj7 QRi QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9K Qb9H Q0V QwA QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qb9M Qor Qsj.
Lemma load_word {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as<-;exists w;reflexivity.
Qed.
  Definition storage_seed {F}(y:state 64 F)owns bs ts arr:=forall h old others bw ow,YhU y h owns bs ts arr old others ->Yl y bs 32=panSem.Word bw ->Yl y ts 32=panSem.Word ow ->exists Src:word 64->Prop,(forall v,Src v ->Y3L others v/\v<>ow) /\ YhN y bw(n2w 20*n2w 8)%w(fun v=>YG1 y h others v/\~Src v/\v<>ow) /\ Y8c y ow Src/\(forall r,List.In r old ->Yq r=bw ->YDw y r).
End Qb9N.
Module Qb9O.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ Qae QJ Qaf QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qat Qbh Qbl Qay QaL Qaa QaT Qau Qhj QJ Qeg.
Import alignment.
Import Qb6R Q0X QaK.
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
Import QN QT QQ QaP Qaa Qh5 Qeg QJ Qaf QmM QG Qhl Qgv Qae Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ QaL.
Import QaZ Qqz Qat QwA QZG QZg QaN3 Qnx Qj7 QRi Qb6S QpS QbC QDN QOm Qa0 Qag Qdh Qb6R Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9K Qb9H Q0V QwA QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qb9M Qor Qsj.
Import Qb9N.
Theorem Yf3C {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(Yyn off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->YhU s hp owns bs ts arr old others ->evaluate(Yyn off,s)=(None,t) ->exists h pre dst post a,old=pre++dst::post/\Yao s bs off(Yq dst) /\w2n hp<=w2n h/\ YhU t h owns bs ts arr(pre++YdP dst a::post)others/\ (forall b n x,YnU owns(pre++post++others)b n ->YC b n x ->memory t x=memory s x) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Run.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ybq s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(YcQ2 s t off bs ts(Yq src)(Yq dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)as(en&fin&ret&Edge&Dst&Src&Fen&Eu&Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaD en hp dst).
{ change(YaD(Yj en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydd en hp owns(dst::rows)).
{ apply(YUL s en hp owns _ Fen);exact(YeX3 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yav(YDy bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yq dst<>Yq q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
assert(GB:forall b n,YDy bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Ydl;lia. }
destruct(YewP initial en fin hp owns(YDy bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YnU owns rows b n ->YC b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YJ _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yj t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yap _ _(proj1 union_keeps_records)(union_body,en)(YJ _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yj en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++YdP dst a::post).
assert(InEq2:forall x,List.In x(YdP dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yn t h)by(change(Yn(Yj t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YewT s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yl;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YewL spec I)].
- unfold old';apply List.Forall2_app;[apply YewU|constructor;[repeat split|apply YewU]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yl in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YDe spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(YaD(Yj t)h(YdP dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:YaD s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(Yf8 s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeX3 t h owns _ _ InEq2);exact(YUL fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Lemma Yf3D {F}(s:state 64 F)b off v v':Yao s b off v ->Yao s b off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma Yf3E {F}(s:state 64 F)base specs items sp:List.Forall2(YaV s base)specs items ->List.In sp specs ->exists r,List.In r items/\YaV s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q&Iq&Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.
Lemma Yf3F {F}(s:state 64 F)base specs items:List.Forall2(YaV s base)specs items ->List.NoDup(map Yq items) ->forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->Yao s base(record_offset sp1)a1 ->Yao s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(Yf3E s base xs rs sp2 Rest I2)as(q&Iq& (Sq&_)).
pose proof(Yf3D s base _ _ _ S1(proj1 R))as X1;pose proof(Yf3D s base _ _ _ S2 Sq)as X2.
apply Nin;replace(Yq r)with(Yq q)by congruence;apply List.in_map;exact Iq.
- destruct(Yf3E s base xs rs sp1 Rest I1)as(q&Iq& (Sq&_)).
pose proof(Yf3D s base _ _ _ S2(proj1 R))as X1;pose proof(Yf3D s base _ _ _ S1 Sq)as X2.
apply Nin;replace(Yq r)with(Yq q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.
  Definition YTv {F}(s:state 64 F)h(old others:list table_instance)(Src:word 64->Prop)bs ts bw ow:=Yl s bs 32=panSem.Word bw/\Yl s ts 32=panSem.Word ow/\ (forall v,Src v ->Y3L others v/\v<>ow) /\ YhN s bw(n2w 20*n2w 8)%w(fun v=>YG1 s h others v/\~Src v/\v<>ow) /\ Y8c s ow Src/\(forall r,List.In r old ->Yq r=bw ->YDw s r).
  Theorem Yf3G {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:mapped initial ->reached QG.entry_call initial(Yyn off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->YhU s hp owns bs ts arr old others ->YTv s hp old others Src bs ts bw ow ->evaluate(Yyn off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\YhU t h owns bs ts arr old' others/\YTv t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Run.
destruct(Yf3C initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yq old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf3E s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yq r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yq dst<>bw).
{ apply(Yf3F s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto)); [rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(YX0 s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YC c n x ->memory t x=memory s x)by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdP dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf31 s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf31 s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YVQ t _ _(fun v=>YG1 s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ysp s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y4e s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf2l s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YYB s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YYB s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
  Import Qawu Qxr QeM Qe2.
  Lemma Yf3H {F}(s:state 64 F)hp r sources:Ybi s hp r ->YW6 s r sources ->Y8c s(Yq r)(Ygu sources).
Proof.
intros(Base&W&Wide&Rep)Values.
destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&Count&Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(YfR(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(Yb1(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.
  End Qb9O.
Module Qb9P.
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
Import QeF Qb9E Qb8f Qbl QZ QT QU QqS Qb9F QKh Qv8 QQ Qbh Qab Qcy QsM Qb8c Qbi QaK QaQ QN Qat Qau Qb9O QaT Qae QbC Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yf3I {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row name key:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->List.In(record_offset row) [8;24;40;56] ->Yn s hp0 ->Yf2U s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Ydf s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YYw off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybq s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya9 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOH _ _ ND))as Dist.
assert(Ne:Yq item<>Yq q).
{ rewrite map_app in Dist.
refine(Yf3F s tx _ _ Tx(proj2(YOH _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite<-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
Qed.
Theorem Yf3J {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 ret:Y7 s bs tx msg fence first owns ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yn s hp0 ->Yf2U s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Ydf s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YYw off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybq s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya9 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOH _ _ ND))as Dist.
assert(Ne:Yq item<>Yq q).
{ apply(Yf0a old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
Qed.
Lemma Yf3K {F}(s:state 64 F)tx hp h off r old fresh warm owns:List.Forall2(YaV s tx)tx_rows fresh ->Ydd s hp owns((old++fresh)++warm) ->List.In off[16;32;48;64] ->Yl s tx off=Word(Yq r) ->YaS s h r ->List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(YYw off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybq s tx tx_rows fresh spec Tx InSpec)as(pre&q&post&Parts& (Sq&_)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(Ya9 s hp h q r(proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.
  Lemma Yf3L {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yf2U s u tx hp ->memaddrs u=memaddrs s ->be u=be s -> (forall off,List.In off[16;32;48;64] ->Yl u tx off=Yl s tx off) ->Yam u bs pl rows n bo arr tx log builder msg fence first ->Yn u stop ->Yf2U u t tx stop ->Yf2U s t tx hp.
Proof.
intros Past D B Slots(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(Ydf u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(YeU s u hp r Tr D B Keep)as Mid.
assert(Su:Yl u tx off=Word(Yq r))by(now rewrite Slots).
pose proof(Yf3K u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su(conj(proj1(proj1 G r Im))(proj2 Mid))b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.
Lemma Yf3M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf2U s t tx hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(Ydf s hp h Ptr H)as Eq;subst h.
pose proof(Yf3K s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
pose proof(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YC in Cell;apply Keep;lia.
Qed.
End Qb9P.
Module Qb9Q.
Import Qb8V.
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
Import Qb9D Qb9P QzT Qb9E Qb2 Qas QZ Qv8 Qvx Qaa QaE Qng QQ Qw1 QnO QN Qat QfQ Qae QdJ Qad QaC QeG QDO Qau QaK QP6 Qbi QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yf3N {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(r:table_instance):= (exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yu9 s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)).
Definition Yf3O {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(a:word 64):=YC bs 80 a \/YC tx 72 a \/YC msg 176 a \/YC log YP a \/exists r b len,Yf3N s bs pl rows n bo arr tx log builder msg fence first L r/\YV r b len/\YC b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yf3O s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma Yf3P r b len a:Yf3N s bs pl rows n bo arr tx log builder msg fence first L r ->YV r b len ->YC b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Yf3Q:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yu9 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Ydf s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrX s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(Yf3P r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(Yf3P r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzk t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzk t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzk t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.
Definition Yf3R:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false;journal_key;strlit "journal";strlit "journal_cap"].
  Theorem Yf3S {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->G s ->R s ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k Yf3R ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,YgA pl bo a ->memory t a=memory s a) -> (forall a,Yf3O s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) -> ((forall a,Yf0E head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M(Pair& (Warm&Fields) &Early)Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(h&old&fresh&warm&Lay).
pose proof(Ydf s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+refine(Yf2S s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia)ltac:(lia)Slab _).
*apply Names;cbn;tauto.
*intros[];apply Names;cbn;tauto.
*intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+pose proof(w2n_lt hp);split.
*split.
-- apply(Yr2 s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(Yih s t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Keep;right;left;unfold YC;rewrite Yo by lia;lia.
*intros a E;rewrite<-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a(or_intror New)(proj1 New))].
- destruct(Yf3Q s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al Span D B Keep BG TG RM Ext)as((ht&old' &fresh' &warm' &New) &Et).
pose proof(Ydf t top ht Pt(proj1 New))as E;subst ht.
refine(Yf2V s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L Rows Lay New(proj1 Span)After D B _ _ _ Et _ _).
+intros k I;apply Names;cbn in I|-*;tauto.
+intros a C;apply Keep;right;now left.
+intros a C;apply Keep;right;right;right;now left.
+intros off r I Slot Tr b len a Seg C.
pose proof(Yf3K s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qb9Q.
Module Qb9R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq Qac.
Import Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qwm.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq Qit QaE Qbb QbL Qbc Qaj QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker Qac.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM Qaj QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QaE QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq Qac.
Import RunInvCont.
Import SiteEm QiP Qwm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 Qaj QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qdu Qbc QbD QQ QaE Qbs ProtectedGlobal Qv8.
Import Qb0j Qb0k FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr.
Local Opaque Yi guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
  Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->YN site0 g a0 ->QJ.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).
Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
      Theorem reader_invocation root(start:state 64 F)site f args:mapped start ->arithmetic_reader 8 f=true ->YcR root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz&Gz&Dz&Bz&_).
apply(Yebh bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold Yx;rewrite Mz,Gz;reflexivity.
Qed.
  Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.
    End GetAccount.
End Qb9R.
Module Qb9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QU Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qdu QaE Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb9R Qb0j Qb0k.
Local Opaque Yi guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    Definition copy_entry(e:state 64 F):=exists dst size,Ya e(strlit "dst")dst/\Ya e(strlit "n")(n2w size) /\ size+32<dimword 64/\w2n dst+size<=dimword 64/\ forall a,Yea6 e bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n dst \/w2n dst+size<=w2n a.
    End SetCode.
End Qb9S.
Module Qb9T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QWB Qazs Qazr QAJ QSD QP6 Qau Qv8 QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qazq Qbc QaE Qbs ProtectedGlobal Qv8.
Import FirstDirectRows QcF QRU QIv.
Import QAJ QSD Qazr Qb0k Qb9R Qb9S Qb0j Qdu Qo3.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End Destroy.
End Qb9T.
Module Qb9U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
        End DestroyStorage.
End Qb9U.
Module Qb9V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QU Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QAQ.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k Qaxm.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  Definition Yf3T(e:state 64 F):=exists addr,Ya e(strlit "t")address/\Ya e(strlit "key")addr/\ (forall hp outer rws,YnB e tx hp log kbuf outer rws ->w2n tx+72<=w2n(Yq outer) /\YBL(Yh guestFn_jdel)e log).
End DestroyStorage3.
End Qb9V.
Module Qb9W.
Import Base.
Import words alignment.
Import panSem.
Import QeG QaC QbG Qay QoK Q7B Qa8 Qau.
Open Scope N_scope.
Theorem Yf3U {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->Yau r<=64 ->let a:=table_arrays_at r in YpV(Yq r)hp(array_keys a)(array_nodes a)(array_order a) (Yc5 a)(table_stride r)(YD bs)(Yau r).
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_&Bounds)Member Width.
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(YD bs)64).
{ left;left;unfold YbC;right;right;right;left;left;left;split;reflexivity. }
apply(YecI hp r(YD bs)8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k(-> & ->)Seg;exact(proj2(proj1 Group r Member)_ _ c k Buf Seg).
Qed.
End Qb9W.
Module Qb9X.
Import Base.
Import words.
Import panSem.
Import QSD QKh QaK QeG QaC Qat Qau Qae QbG Qay QcN.
Open Scope N_scope.
Theorem Yf3V {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp&old&fresh&warm&Layout)BsBuf Log Tx Fp.
change(Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold YbC;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YC in*;try lia.
assert(Away:YU buf 64 b len);[|unfold YU in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y6e s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yq r) /\YaS s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Import string.
Import mlstring.
Import Qb9S QT.
Import finite_map.
Import panProps.
Import Ast.
End Qb9X.
Module Qb9Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb9V Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
    Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YD bs).
Hypothesis SkHi:w2n(YD bs)+64<=w2n log.
    End DestroyStorage4.
End Qb9Y.
Module Qb9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QcN QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal Qae.
Import QZ.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb9V Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k Qb9Y Qb0n.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
Lemma marks_frame {F}(x y:state 64 F)tx:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yebn x tx ->Yebn y tx.
Proof.
intros Mm Gg Dd Bb Mr h H;unfold Yn in H;rewrite Gg in H;destruct(Mr h H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Mm;exact S.
- exact(Yij x y h r Mm Dd Bb Tr).
Qed.
      Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yebn x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YD bs).
Hypothesis SkHi:w2n(YD bs)+64<=w2n log.
  End MarksPaths.
End Qb9Z.
Module Qb9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu QaE Qbs ProtectedGlobal Qv8.
Import Qb9V Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k Qb9Y Qb9Z Qb0n Qi7.
Local Opaque Yi guestAst evaluate.
Definition Yf3W:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set") [panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].
Definition Yf3X:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent YoE.
Local Opaque YoE.
  Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yebn x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YD bs).
Hypothesis SkHi:w2n(YD bs)+64<=w2n log.
  End GetStorage2.
End Qb9a.
Module Qb9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb9V Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAJ Qb0k Qb9Y Qb9a QkJ Qb9Z Qb0n Qi7.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
  Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yebo x bs tx msg.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YD bs).
Hypothesis SkHi:w2n(YD bs)+64<=w2n log.
End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yebo x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YD bs).
Hypothesis SkHi:w2n(YD bs)+64<=w2n log.
  End GetStorage3.
End Qb9b.
Module Qb9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSM QSo QaP QTq QSP QSI QSC QaT QDO QOm Qu3 QTH QTI QjN QCF QRz Qazs Qazr QP6 Qbi Qv8 QaK Qazt Qb0m QTx QWB QSD QAJ Qau Qb0n QkJ Qb9b QSf.
Local Opaque Yi guestAst evaluate.
  Lemma Yf3Y {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:Yn s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:Ybi s hp r).
{ destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Ydf s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_);exact(proj1(proj1 Gr' r I)).
- pose proof(Ydf s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydf s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq&Wq&Wide&Rep);exact(YcI s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
    End Qb9c.
Module Qb9d.
Import Qat Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 Qdo ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfc Qbl Qce QeK QaT QG Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn Qac Qhf Qan Qag QbY Qab Qay Qau Qfw Qe6 Qa0 Qa8 Qat.
Import alignment.
Import QeF Qdi QcY QcX.
Import alignment.
Import Qfk Qas9 Qas8 QasD Q6U QasE QasF QaeX Qeg QjA QQ QsM Qdo Qe7 QG Qab QbL QaP Qnk Qgv QyI.
Local Abbreviation body:=Ycu.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QasH Qks Qjb.
Local Example suffix_keeps_nibble:keeps_key YaG Ytq body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf3Z input ctxt s0 k sys s t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a -> (exists b n,regions b n/\YC b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFU s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YJ _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJ4 body s(Yja a(memory s a))Ye5A 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxf _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye5A in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye59 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(YpQ Ybjp body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Yla en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfK _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye4s start s en z cap a lower val M Base Root U P(YYt _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye4r en z nib a val(YJ _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye51 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye4p start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye4q start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qb9d.
Module Qb9e.
Import Qb8V.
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
Import Q2P QzT Qb9Q Qas Qcj QT Qag Qaw QSD Qau Qb9c Qb9F Qan Qvx Qaa Qah QaE Qg0 QQ QcY Qac Qai Q6U Qaq QJ Qcv QY QN Qat QG Qar3 Qb9d QasH QfQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))YdzY.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycu)Yf3R=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yf3a {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:= ((b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YP) \/exists r,Yf3N s bs pl rows n bo arr tx log builder msg fence first L r/\YV r b len) \/ (b=log/\len=w2n fence-w2n log) \/ (b=pl/\len=64) \/ (b=bo/\len=72).
Theorem Yf3b input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3a s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFU s X ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> ((forall a,Yf0E head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yac _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgH s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(Ycu,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k Yf3R ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycu,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YP)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YC b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf3Z input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(Yf3S head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YC;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yezw s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold YgA;cbn[List.In];tauto))as B.
rewrite Yo in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a[<-|[<-|[<-|[<-|[]]]]].
all:first[apply(W pl 64 _);[right;right;left;auto|unfold YC;rewrite Yo by lia;lia|lia|lia|lia|rewrite Yo by lia;lia] |apply(W bo 72 _);[right;right;right;auto|unfold YC;rewrite Yo by lia;lia|lia|lia|lia|rewrite Yo by lia;lia]].
- intros a I.
assert(Fp:Yea6 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf2Y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YP a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf3Y s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.
Definition YKr(pl b:word 64) (len:N):=b=n2w 88/\len=w2n pl-88.
Theorem Yf3c input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3a s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)YaG=Some(ValWord nib) ->YFU s(YKr pl) ->YFU s X ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(Yf3b input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next&Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_&_&Sfront&_&Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Low by lia;lia.
- pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
apply(Yf3Z input ctxt s0 k sys s t ret nib hp a lower(YKr pl)Decl Sys At U Pair H Limit Nib Sfront(Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists(n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold YC;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End Qb9e.
Module Qb9f.
Import Base Classical.
Import words.
Import Qb9e Qau.
Open Scope N_scope.
  Lemma YBW(pl bs msg:word 64)item:88<=w2n pl ->w2n pl<=w2n msg+176 -> (forall c k,YV item c k -> (w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c) ->Yav(YKr pl)item.
Proof.
intros Low High Loc b n c k[-> ->]In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qb9f.
Module Qb9g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC QDq Qbi Qa8 Q8z QtD Qbh Qg2 Qbl QTC QajE.
Theorem Yf3d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Ready:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YM3 en fin hp item key(n2w 1)rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qb9g.
Module Qn9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QTC QR0 QQf Qaiu QcX Qj9 QaK Qb9g QgT QeF Qbk QJ QaD Qab QaT QU Qad QN QT QQ Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=YnI(Yh guestFn_get_account_optional).
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y1V s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Ydae initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Y47 s t tx Eq Linked)(conj Lo Hi)).
- right;exact(YLM phase s t tx key Eq Heap).
Qed.
Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- destruct(Yda2 s t bs pl rows n bo arr tx log builder msg fence first key Tables Linked Lo Hi Map Key Run)as(Next&Reads).
split;[exact Next|intros _;left;auto].
- destruct(Ydaf phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Heap Map Key Run)as(Next&Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.
Definition YUK {F} root(start:state 64 F)a:Prop:=forall s t value,reached root start after_block_read s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem Yf3e {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start block_lookup_tail s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")target ->scratchStart<=w2n a ->YUK root start a ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqn _ _ s t target ret Visit(proj1 Ms)Key Run)as[Same|(mark&marked&before&done_&value&AtMark&Entry&K&Mark&Next&_&AtWitness&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(Ycs s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Yf3d mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(Yj before)a=memory mark a);rewrite Next;exact Keep.
Qed.
Lemma YEQ {F}(s t:state 64 F)key:Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Ya t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(Ydi s t None _ _ Run)as(body&ls&rt&value&last&Entry&Eval&Exit&Bind).
unfold Ya;rewrite Bind;exact Addr.
Qed.
Theorem Yf3f {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n a ->YUK root start a ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Yda9 s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEQ s u key Addr Mark)as Au.
destruct(Yze _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- rewrite<-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Yda9 mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Yf3e root start marked last key value a bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark(YEQ mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite<-FirstMark;change(memory(Yj t)a=memory(Yj u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qn9.
Module Qb9h.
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
Import QT QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qad Qg7 QaT Qau Qat Qbl Qdi QbC QaK Qado Qcy Qa0 Qbh Qa8 QtM Qadp.
Open Scope N_scope.
Import QL5 QaQ.
  Theorem Yf3g {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybi s hp r ->Ybi t stop r ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes addr ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya9;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdEP s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept&W).
split;[|exact W];rewrite<-ListEq in Kept,Unique.
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YoL s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
Theorem Yf3h {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop ns ord:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybi s hp r ->Ybi t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes addr ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya9;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdER s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept&W).
split;[|exact W].
set(move:=YdES r hp ns ord).
assert(Fixed:forall l,~List.In(Yq r)(map Yq l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YdES;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yq r)(map Yq pre++map Yq post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YdES;destruct(classical_dec _)as[_|D];congruence. }
rewrite<-Changed,!map_app in Kept;rewrite<-ListEq in Unique.
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YoL s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YdEU;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YdEU;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YdEU;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[rewrite<-!map_app,map_map;change(List.NoDup(map(fun q=>Yq(move q))((old++fresh)++warm)));replace(map(fun q=>Yq(move q))((old++fresh)++warm))with(map Yq((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YdET);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End Qb9h.
Module Qb9i.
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
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcN.
Import Qab QLu QaM QIL Qad Qg7 QaT Qau Qat Qa8 QtM Qadp Qlc QrE QsM.
Open Scope N_scope.
Import Qb9h QaQ.
  Theorem Yf3i {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> ( (YaS t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Yla s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YpY s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(Yrw t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(Yf3g s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(Yf3h s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End Qb9i.
Module QYK.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ Qg4 QaX Qae Qad.
Import SourceSemantics.
Import QaT QaL Qaa.
Import lemmas.
Import QZ QU Qaa Qhf QbY Qab Qau Qfw Qa0 Qa8 Qat.
Import alignment.
Import Qao QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qaa QZ Qh7 Qhx QaX Qa0 Qat QbL Qbb Qg7 Qau Qa8 Qx7 QcN.
Import asm.
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QaM Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcN.
Import Qab QLu QaM QIL Qad Qg7 QaT Qau Qat Qa0 Qa8 QtM Qadp Qlc Qad7 Qad8 Qx7 Qaj6 Qaiy Qaj2 Qao QTC QR0 QrE Qaj4.
Import Parameters SourceSemantics.
Import QT QaQ Qa0 QnJ Qaa QaL QZ Qau Qa8 QaT Qat Qae Qad Qaiy Qaj2 QcN.
Open Scope N_scope.
Import QR0 Qaj6 QTC Q9a Qaj4 Qnl Qb9h Qb9i.
  Lemma YhO {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros E G;apply(Yje s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Theorem Yf3j {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,w2n hp<=w2n stop ->post stop r) -> (YaS t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Yf3i s t bs tx msg fence first owns o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
Theorem Yf3k {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence firstmsg(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdaS first s hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ YdaT first t stop target key/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Y7 t bs tx msg fence firstmsg owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(Yf3j s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret(fun stop target=>YdaT first t stop target key)Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(YdaH s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaS t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdBQ s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YdaP s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
Theorem Yf3l {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLp(Yq r)(array_order(table_arrays_at r))(Yc5(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Layout&_).
destruct(YdEm s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep&Fit).
pose proof(YdBR s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(YpY s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YdEn s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(Yrw t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(Yf3g s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(Yf3h s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem Yf3m {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaS s hp item ->YLp(Yq item)(array_order(table_arrays_at item))(Yc5(table_arrays_at item))key hp(Yau item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yq target=Yq item/\Yau target=Yau item/\YaS t stop target) /\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
destruct(Yf3l en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret(YhO s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiL s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply YhO;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YiL fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
Theorem Yf3n {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaS s hp item ->YdaS initial s hp item key ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YdaT initial t stop target key/\Yq target=Yq item/\Yau target=Yau item/\YaS t stop target) /\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:YdaS initial en hp item key)by(destruct initial;[exact Rel|exact(Ydac s en _ _ _ Entry Rel)]).
destruct(Yf3k initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret(YhO s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply YhO;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Ydac fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YiL fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
Theorem Yf3o {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y1V s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\Y1V t tx.
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(Yf3m s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yf3p {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ydae initial s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(if initial then Ydae false t tx key else Y1V t tx).
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(Yf3n initial s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yao t tx 8(Yq target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
Theorem Yf3q {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR[(A&Hi&Fit)|H]M Key Run.
- destruct(Yf3o s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Yf3p phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End QYK.
Module QtS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeF QaD QcX QT QU QRg Q1u Qg2 QQ Qn9 QQf Qac QgT Qj9 QJ Qab QaK QaT Q3Y Qad.
Open Scope N_scope.
Definition Yfn {F}(s:state 64 F)bs key:Prop:= (YcO s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/YZR s bs key.
Local Lemma Yf3r {F}(s t:state 64 F)bs key:Yj t=Yj s ->Yfn s bs key ->Yfn t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Yoa s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YE0 s t bs key Frame Heap).
Qed.
Local Lemma Yf3s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfn s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Yfn t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y9j s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Ydab s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.
Definition YHE {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=forall en t value,reached root start after_block_read en ->R en ->evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.
Theorem Yf3t {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start block_lookup_tail s ->R s ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start R ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqn _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycs s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(Yf3r s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(Ycs marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(Ycs done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit(Witness before done_ ret AtWitness Tb Read)).
Qed.
Local Definition optional_tail:=YnI(Yh guestFn_get_account_optional).
Theorem Yf3u {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->R s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start R ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Yf3s s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEQ s u key Addr Mark)as Au.
destruct(Yze _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Ycs u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Yf3s mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yf3r u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
exact(Ycs last t _ _ _ _ _ _ _ _ _ _ _ _ Exit(Yf3t root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ(YEQ mark marked key AddrM MarkM)Witness Read)).
Qed.
End QtS.
Module QTg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb2N QaD QT Qaw Qan Qah Quh QQ Qac QbB Qab Qaj QJ Qfn QhJ QY QN Qdf QtL QG Qae Qbs Qad Qak.
Open Scope N_scope.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yf3v input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yy) -> (forall u v hp next,R u ->table_heap_frame u v hp next ->R v) -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite YwS in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s(set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Yke _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.
Theorem Yf3w input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s ->w2n YG<=w2n bs -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(Yf3v input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(Yef u v bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(Tables&Indexes&Floor&Links).
exact(Ysm u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.
Import Qat.
Theorem Yf3x input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s ->w2n YG<=w2n bs -> (forall en last v,reached root scope optional_body en ->R en ->evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last/\forall a,YC msg 176 a ->memory last a=memory en a) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u/\forall a,YC msg 176 a ->memory u a=memory s a).
refine(Yf3v input ctxt initial k root scope s t ret P D Root Visit(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame(Ready&Old);split.
+exact(Yef u v bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame) (f_equal(@be 64 HostMemory)Frame)Ready).
+intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u(Ready&Old).
destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next((Tables&Indexes&Floor&Links) &Old)Frame;split.
+exact(Ysm u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+intros a Own.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&_&_&Msg&First&_).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Fit:w2n a+8<=w2n hp)by(unfold YC in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At(Ready&Old)Read.
destruct(Optional en last v At Ready Read)as(Next&Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End QTg.
Module Qb9j.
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
Import QT QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qac Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal QcN.
Import QLu QaM QIL Qg7 Qau Qbl QaK Qa8 Qadp QwJ QT QJ QQ QeF QaT Qae Qad Qab QU Qat Qaa QZ Qh7 Qhx QaD QqS.
Import Parameters.
Import QaX QcX Qac QbL Qbb Qa8.
Import QeF Qbl QZ QT QU Qaa QQ QgT Qab QaK Qat Qau QaT Qae QcN Qad QqS QRg Qg7.
Import panSem.
Import QeF QaD QcX QRg Q1u Qg2 Qn9 QQf Qac QgT Qj9 Qab QaK QaT Q3Y QqS Qaa.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import QQ Qg4 QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT QZ QU Qaa Qac Qhf QaD QbY Qab Qau Qfw Qa8 Qat QeF Qg7.
Import QcX Qj9 QAz Qao QaK QgT QQf Qg2 Q3Y QRg Q1u.
Import Parameters SourceSemantics.
Import QT QaQ Qbl QnJ Qaa QZ QaK Qau Qa8 QaT Qat Qae Qad QcN Q9a QgT.
Open Scope N_scope.
Import QYK Qg2 Q1u QtS Q3Y QgT.
  Theorem Yf3y {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBO(Yq r)(array_order(table_arrays_at r))(Yc5(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Y7 t bs tx msg fence first owns/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(Yf3l s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.
Theorem Yf3z {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YcO s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcO t bs.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yq item))by(change(Yl(Yj en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf3l en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaJ item hp key(n2w 1)rv(YhO s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiL s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply YhO;[exact Exit|exact Rt]|].
apply(Yoa fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ BsR).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yq item));rewrite Entry;exact Slot.
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yf40 {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:let R:=fun u=>Y7 u bs tx msg fence first owns in R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZR s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yq item))by(change(Yl(Yj en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf3y en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaJ item hp key(n2w 1)rv(YhO s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YiL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply YhO;[exact Exit|exact Rt].
Qed.
Lemma YiX {F}(s t:state 64 F)bs key:Yj t=Yj s ->Yfn s bs key ->Yfn t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Yoa s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YE0 s t bs key Frame Heap).
Qed.
Lemma Y10 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfn s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Yfn t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y9j s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Ydab s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.
  Theorem Yf41 {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start(fun u=>RM u/\RO u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqn _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(YhO s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycs s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhO s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked/\RO marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf3z mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf40 mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz&TzO).
pose proof(Ycs marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhO marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd&WdO).
exact(conj(Ycs done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(YhO done_ t _ _ _ _ _ _ Exit WdO)).
Qed.
Local Definition optional_tail:=YnI(Yh guestFn_get_account_optional).
  Theorem Yf42 {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start(fun u=>RM u/\RO u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf3q true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(Y10 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEQ s u key Addr Mark)as Au.
destruct(Yze _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycs u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(YhO u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhO u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf3q false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(Y10 mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yf41 root start marked last key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ(YEQ mark marked key AddrM MarkM)Witness Read)as(Lm&Lo).
exact(conj(Ycs last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(YhO last t _ _ _ _ _ _ Exit Lo)).
Qed.
End Qb9j.
Module QxJ.
Import Qdi Qbl.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa0 Qa8 QbC Qbs.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QT Qab QJ Qbi Qae Qbs Qad.
Import asm.
Import Qao Qa3 Qoa Qa6.
Import ProtectedGlobal.
Import QLu QaM QIL Qdi Qadp.
Import QJ Qh7 Qhx QaX QbL Qbb Qbi Qa8.
Import Qbl QT Qab Qau QaT Qae QbC Qa0 Qad Qg7.
Import panSem.
Import QT QJ Qab QaT Qad Qa8 Qdi Qg7 QbC.
Import Qao Qbi.
Import Parameters SourceSemantics.
Import QT QaQ Qa0 Qbl QnJ Qau Qa8 QaT Qae Qad.
Open Scope N_scope.
Import Qbi Qbs.
Lemma Yf43 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.
Lemma Yt7 {F}(s t:state 64 F)bs tx msg fence first owns hp stop:Y7 s bs tx msg fence first owns ->table_heap_frame s t hp stop ->Y7 t bs tx msg fence first owns.
Proof. intros G[H E A Span B T D By W];exact(Yf43 s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.
  End QxJ.
Module Qb9k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 Q8z QtD Qbh Qg2 Qbl QTC QajE QsM QaC.
Theorem Yf44 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfK _ _)Apart b len Own)Cell).
Qed.
End Qb9k.
Module QZM.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qbl Qdi Qbi QaK Qat Qau QaT Qae QbC Qa0 Qad.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qan Qai QJ QRm QaK QG Qae Qad Qat.
Import words.
Import panLang.
Import SourceSemantics.
Import QT QJ QG Qdi Qbl.
Import alignment.
Import Qai.
Import Base Classical.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QY QaX Qae Qad Qbl QaT QG.
Import lemmas.
Import Qhf Qan QbY Qab Qau Qfw Qa0 Qa8 QbC Qat QaK Qbs.
Import Ast HostMemory.
Import QT Qan Qab QJ QY Qbi QaK QG Qae Qbs Qad.
Import asm.
Import Qa3 Qoa Qa6 QY.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp.
Import QG Qh7 Qhx QaX QbL Qbb.
Import Qbl Qau Qae Qa0 QT QJ Qab QaT Qad Qa8 Qat Qdi Qg7 QbC.
Import Qao QaK Qbi.
Import Parameters SourceSemantics.
Import QT QaQ Qa0 Qbl QnJ QaK Qau Qa8 QaT Qat Qae Qad QtS Qbi Qbs.
Import extra.
Import QT QaP Qad Qh5 Qeg QJ QmM Qai QG Qhl Qgv QY Qae Qj7 Qab Qh7 Qat QaT Qdi Qbl QaM Qan.
Open Scope N_scope.
Import QbM QRm QQ8 QSQ.
Lemma Yf45 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len P88 Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
  Lemma Yf46 input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHE(Yh guestFn_get_account)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf45 en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End QZM.
Module Qb9l.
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
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qaq QhS Qdu Qao.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QF5 QxB QWM Qhx QaMl QyI QaMs QaMm QcY QhG Qhp QcX QaEm QaP Qye Qgv Qaqw Qae Qai QaYc QBI Qad.
Local Opaque guestAst Yi evaluate.
Theorem Yf47 input ctxt s0 k en st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM en ->reached YaM en after_block_read st ->scratchStart<=w2n addr ->Yn st base ->w2n base<=w2n Yy ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaG=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(YkG st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold Ycv1 in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+refine(Ybps start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yja addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPR start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YIr site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Yxf _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YcvS start st u base lower M Base U Saved(reached_trans _ _ _ _ _ _ Root Sub)Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcOo(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(YdyX st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcOn(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOy start u field_state Yws xs _ ls rt i e val(proj1 M) (YYt input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ynp in*;rewrite(YcOq start u t Yws xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yai YaG Yrx(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(YcvX st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qb9l.
Module Qb9m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qa8 Q8z QtD Qbh Qg2 Qbl QTC QajE QrE.
Theorem Yf48 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) -> (forall k,List.In k YxW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ exists stop,Yn t stop/\w2n stop<=w2n Yy.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YpY en fin hp rv Me Ptr Al Lim Body)as(Gl&stop&Hp&_&_&Fit).
split.
- intros k In;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End Qb9m.
