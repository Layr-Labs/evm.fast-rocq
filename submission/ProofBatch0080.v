From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0031 ProofBatch0012 ProofBatch0033 ProofBatch0034 ProofBatch0032 ProofBatch0013 ProofBatch0039 ProofBatch0036 ProofBatch0038 ProofBatch0052 ProofBatch0041 ProofBatch0070 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0061 ProofBatch0046 ProofBatch0047 ProofBatch0065 ProofBatch0056 ProofBatch0011 ProofBatch0072 ProofBatch0079 ProofBatch0068 ProofBatch0057 ProofBatch0078 ProofBatch0067 ProofBatch0040 ProofBatch0043 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0071 ProofBatch0076 ProofBatch0077 ProofBatch0074 ProofBatch0055 ProofBatch0020 ProofBatch0060 ProofBatch0059 ProofBatch0063 ProofBatch0022 ProofBatch0035 ProofBatch0019 ProofBatch0062 ProofBatch0037 ProofBatch0010 ProofBatch0049 ProofBatch0075 ProofBatch0042 ProofBatch0050 ProofBatch0073 ProofBatch0058 ProofBatch0064 ProofBatch0066.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require combin.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.

Module Qb7m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz Qe0 QdN Qbv Qaw Qsh Qae QmA.
Import alignment.

Import QbO Qft Qcq QfO QcY QcG Qdx Ql3 QbN Qdo QaS.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yf1A(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f[])_=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Lemma Yf1B:
forallb(YaG Yf1A YlV)(functions guestAst)=true/\
forallb(YaG Yf1A Yje)(functions guestAst)=true/\
forallb(YaG Yf1A writer_family)(functions guestAst)=true/\
YjS[]sys_body=true/\YhI sys_body=true/\excludes_site YlQ Yl2 sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yf1C:Yf1A Yfc=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem Yf1D {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start Yfc s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P At Time;destruct Yf1B as(W&I&_).
refine(YkR Yf1A start s _ lower W I eq_refl eq_refl _ _ _ M B U P Yf1C At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yf1E {F}(first before:state 64 F)low:
code first=Yi ->YaJ low(globals first) ->reached sys_body first Yfc before ->
YaJ low(globals before).
Proof.
intros C Init At;destruct Yf1B as(_&_&Table&Marks&Pure&No).
assert(NoInit:forall q y args,reached sys_body first q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdM sys_body first low 0).
{ apply(YbdP sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdI sys_body first lower(Yks low)C(YZL sys_body first low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdI sys_body first 0(Yks low)C(YZL sys_body first low C NoInit 0 Saved)
Yf1A Table Init Pure _ _ At Yf1C(N.le_0_l _)).
Qed.
End Qb7m.

Module QEJ.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaC QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlr Qanu Qana QuS Qfe Qbs QeR Qfr Qae Qad QbO QHz QHm QG4 Qco Qb7k.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb7l Qb7m Qay6 QDR Qc1 QaV QbO Qav QaS Qes Q4z Qdj QaH QZ Qb9 Qb4f Qb7g Qa5 Qcj Qas QbR Qaq.
Definition YBc {F}(s:state 64 F):=forall hp ac st,Yo s hp ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ac)) ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s hp ac ->YaB s hp st ->builder_indices_apart ac st.
Example system_account_index_name:
forallb(Qah.entry_ok(Yag false)QeG.Yhh)(functions guestAst)=true/\
keeps_key(Yag false)QeG.Yhh sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yf1F {F}(s t:state 64 F)lo buf(hp top:word 64)p:
code s=Yi ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->
initialized_builder_tables s lo buf YvL ->YePL lo buf s t ->
memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->YBc t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(YeuS s lo buf hp Low Fit Built)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Move:forall r,YaB s hp r ->(forall b n,YZ r b n ->w2n lo<=w2n b/\ w2n b+n<=w2n buf) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold YB in Cell;apply Keep;lia. }
pose proof(Sa(Yx ac)88(or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss(Yx st)88(or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:YaB t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:YaB t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(Yak _ _(proj1 system_account_index_name)_ _ _ _ C(proj2 system_account_index_name)At)),Na in N0.
rewrite(proj1(YePN s t p C At)),Ns in N1.
assert(a=ac)by(apply(Ya7 t h top a ac(YaQ t h a R0)(YaQ t top ac Ar));now injection N0).
assert(b=st)by(apply(Ya7 t h top b st(YaQ t h b R1)(YaQ t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End QEJ.

Module QO3.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QEJ Qb7h QzK Q2o QXz Qb7g Qas QbR Qad Qbz QY Qaq.
Open Scope N_scope.

Lemma Yf1G {F}(s t:state 64 F):
YLj s t ->Yro s t ->YBc s ->YBc t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0&H&R&G);destruct(St h b P M B)as(h1&H1&G1&R1).
unfold Yo in H,H1;rewrite H in H1;injection H1 as<-;exact(Old h0 a b H G G1 R R1).
Qed.

Definition Ysh {F}(s:state 64 F)bs:=
YBc s/\ Yf11 s(Yaa(memory s)bs 72).

Lemma Yf1H {F}(s t:state 64 F)bs:
Yro s t ->
(forall h item,Yo t h ->YaB t h item ->
Yj t bs 72=Word(Yx item) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx item)) ->
forall W,YBq s bs W ->forall b len,YZ item b len ->W b len) ->
(exists tab,Yj t bs 72=Word tab) ->
Ysh s bs ->Ysh t bs.
Proof.
intros Origin Advance(tab&Cell) (Names&Block).
assert(Transfer:forall h st r,Yo t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) ->
YaB t h st ->YaB t h r ->(Yj t bs 72=Word(Yx r) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0&H&N&Ready).
intros b len c k S T.
refine(Advance h r P Rr Select(fun b len=>forall c k,YZ st c k ->YU b len c k)_ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:Yx ac=Yaa(memory s)bs 72)by(change(Yx ac=theWord(Yj s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A(or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(Yx r=theWord(Yj t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End QO3.

Module Qb7n.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QeH Qb3g Qty Qb3h Qb3i QYf Qno Qsm QCS Qjw Qac QaQ QU Qb7L QiL Qcw.
Import SourceSemantics Parameters.
Import Qb3N Qb7M QTt QdE QbV QcB Qan Qaj Qai QaV QfH Qb66 Qb7O Qb7L Qb3L QYf QiL Qb7P Qb7Q Q1x Qb7R QBf Qjz Qas Qaq Qad Qb7U Qb7V Qb7W QbR Qb7J Qb7Y QGO Q2o QM9 QBh Qb7d Qb7i Qb7j QO3 QzK Qbz Qb7h QEJ.
Lemma Yf1I {F}(s:state 64 F)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->exists tab,Yj s bs 72=Word tab.
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&Rows&_).
destruct(Ybl s bs _ _ YaF Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&_& (S&_)).
exists(Yx q);exact(proj2 S).
Qed.
Lemma YK4 {F}(s t:state 64 F)bs:
Yl t=Yl s ->Ysh s bs ->Ysh t bs.
Proof.
intros E(A&B);split;[exact(Yf1G s t(YFQ s t E)(YCW s t E)A)|].
change(Yf11 t(Yaa(memory(Yl t))bs 72));rewrite E;exact(Yf14 s t _ E B).
Qed.
Theorem Yf1J input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
YdN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu X s dir packet) ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhY s aw addr ->
YMu s dir buf ->Ysh s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yro s t/\YMu t dir buf/\ Ysh t bs/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjr s bs tx msg owns X ->Yjr t bs tx msg owns Y) /\YLj s t/\Yf0i t bs Y/\YdN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ylu Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yph block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YCW s t Eq)|]. split;[exact(Yf13 s t dir buf Eq Span)|split;[exact(YK4 s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Yaa(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YRX s t bs tx msg owns X Eq)|];split;[exact(YFQ s t Eq)|split;[exact(Yf0j s t bs X Eq Cover)|]];exact(YIs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YIs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhY en aw addr)by(change(YhY(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yj en bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yo(Yl en)hp)in Hp;now rewrite Entry in Hp|change(YaB(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yx r))in S;now rewrite Entry in S]. }
destruct(Yf15 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Yf13 s en dir buf Entry Span)(proj2(YK4 s en bs Entry InitialSep))Exec)as(OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Ylf input ctxt s0 k out before _ D Root To),<-(Ylf input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(Yf0a en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(Yf0c input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(Yf0d input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(Yf16 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YIs fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Yf13 fin before dir buf Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Ysh fin bs)by(exact(conj(Yf1G en fin Am OriginM(proj1(YK4 s en bs Entry InitialSep)))ApartM)).
assert(SepW:Ysh last bs).
{ apply(Yf1H before last bs OriginW);[|exact(Yf1I last bs tx msg fence first owns(proj1 Done))|exact(YK4 fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split;[exact(YEs s en _(YCW s en Entry) (YEs en fin _ OriginM(YEs fin before _(YCW fin before Next) (YEs before last _ OriginW(YCW last t Exit)))))|].
split;[exact(Yf13 last t dir buf Exit SpanW)|split;[exact(YK4 last t bs Exit SepW)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Yaa(memory last)tx 40=Yaa(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yf0P en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YRX s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YRX last t bs tx msg owns Y Exit).
exact(Yf0g input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YRX fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YCo s en t(YFQ s en Entry)(YCo en fin t _(YCo fin before t(YFQ fin before Next)(YCo before last t _(YFQ last t Exit))))).
- exact(Yf0a en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yei en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(Yf0c input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(Yf0j last t bs Y Exit);intros hp r H R S.
destruct(Yf0d input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Yrx fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yei fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(Yf0j fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YIs last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
End Qb7n.

Module Qb7o.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w Qa5 QBh QFm.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yag true)YeEZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf1K {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X u dir packet) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
YdN z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(Yeb9 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y0m)by(change(List.In cmd(map snd YsO));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeEZ cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(proj1 Next)|].
eapply Yeb1;[exact Cat|exact Dom|exact Byte|exact(Yap _ _ vector_index_closed(cmd,u)Code(Ks false)_ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep((Packet&Warm) &Storage&ix&Named&Width&Ready&Safe).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Yeb7 u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yezi start en u z cmd h dir parts records zones rv X packet Body M Base Root(Yn _ _ _ _ _ _ Build Here)Storage Dir
ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End&Done).
destruct(Yeay start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(_top&_parts&_rs&_zs&_&_&_&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(Yeb0 u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(Yeb4 u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|split;[exact Width|split]].
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF u z h top _ _ _(table_lanes ix)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a(Safe p len S)C).
+intros p len S;exact(YW6 h _ _ _ _ _ _ _ _(Safe p len S)(proj2(Yda u h ix p len Ready S))Step).
Qed.
End Qb7o.

Module Qb7p.
Import QzK.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH Qjz QBf Qb6i Qb6w Qa5 QBh QFm Qb7o QM9 Qbz.
Theorem Yf1L {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybo en ->
List.In(f,cmd)YsO ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X u dir packet) ->
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yoa x u tx ->
YMu u dir buf ->Yro u z/\ YMu z dir buf/\Yaa(memory z)tx 40=Yaa(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y9n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yei _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YZ r)key/\ Ybe u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y8M start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeau x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y0m)by(change(List.In cmd(map snd YsO));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeEZ cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Yeb7 u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yf0s start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))
as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yf0v u z hp top ix H Named Ready60 ltac:(rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(Yf0m z dir buf top ix);[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(Yeay start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold Yaa;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.
End Qb7p.

Module QCn.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb7n QM9 QBh Qb7d Qb7i QO3 QzK Qbz Qb7p Qb7o.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx st)) ->
YaB s hp st ->forall b len,YZ st b len ->X b len.
Lemma Yf1M {F}(s t:state 64 F)(X Y:word 64->N->Prop):
Yro s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h&P&G&Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qb7Z Q8l.
Lemma Yf1N {F}(s:state 64 F)dir buf packet:
Yf0k s dir buf packet ->named_storage_index_covered s(YY2 s dir buf packet).
Proof.
intros(h&ix&H&Named&Width&Ready&Guard)hp st P N R b len Seg.
assert(st=ix)by(apply(Ya7 s hp h st ix(YaQ s hp st R)(YaQ s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition YPo {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdN u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X u dir packet) /\
YMu u dir buf/\Ysh u bs/\w2n buf<=w2n(Yaa(memory u)tx 40) /\named_storage_index_covered u X.
Lemma Yf1O {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl v=Yl u ->YPo u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YPo v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YIs u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Yf13 u v dir buf E Span)|split;[exact(YK4 u v bs E S)|]]].
split;[change(w2n buf<=w2n(Yaa(memory(Yl v))tx 40));now rewrite E|exact(Yf1M u v X X(YCW u v E)(fun _ _ H=>H)Cov)].
Qed.
End QCn.

Module Qb7q.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaI Qbj Qac Qaq Qd5 QGO QaR Qkj Qas Qbt Qcj Qb9 Qbs QaQ Qbd Qad QY QaH QbR Qb69 QJ QQ QG Qxb Qae Qa5 QaO.
Open Scope N_scope.

Lemma Yf1P(base other:word 64)len size(X:word 64->N->Prop):
8<=len ->w2n base+len<=dimword 64 ->0<size ->
(forall a,YB base len a ->exists b n,X b n/\YB b n a) ->
(forall b n,X b n ->YU b n other size) ->YU base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover(n2w x)ltac:(unfold YB;rewrite B;unfold x;lia))as(p&cap&Own&Word).
specialize(Away p cap Own);unfold YB in Word;rewrite B in Word;unfold x in Word;unfold YU in*;lia.
Qed.
Lemma Yf1Q {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:
Y7 s bs tx msg fence first region ->Yjr s bs tx msg region X ->
Yo s hp ->Ybe s hp r ->Yj s bs 72=Word(Yx r) ->
YaB t top st ->Yav X st ->Yav(YZ r)st.
Proof.
intros(h&os&fs&ws&P&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Cover H R Field Ready Apart.
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ybl s bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&E& (_&Slot) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Gr q J))R);change(Yj s bs 72=Word(Yx q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L&W&Wide&Live);destruct Ready as(Lt&Wt&Sz&Ct).
intros b n c k Seg Other;destruct(YcA s hp _ _ _ _ Live L Wide b n Seg)as(_&Mn&Fit).
pose proof(Yha t top _ _ _ _ Ct Lt Sz c k Other)as(_&Mk&_).
apply(Yf1P b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.

Definition Yf1R {F}(s:state 64 F)row:=
forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->Yav(YZ row)ix.
Lemma Yf1S {F}(s t:state 64 F)row:
Yl t=Yl s ->Yf1R s row ->Yf1R t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(Yo(Yl t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in N;now rewrite E in N|change(YaB(Yl t)h ix)in R;now rewrite E in R].
Qed.
Theorem Yf1T {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:
mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached QG.entry_call initial(YhF true)s ->
Yo s hp ->alignment.aligned 3 hp ->w2n hp<=w2n Yz ->Parameters.sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->Ya s(mlstring.strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall b n,X b n ->YU b n buf 64) ->YDR s hp buf X ->
Y7 s bs tx msg fence first region ->Yjr s bs tx msg region X ->
Ybe s hp r ->Yj s bs 72=Word(Yx r) ->
evaluate(YhF true,s)=(Some(panSem.Return ret),t) ->Yf1R t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(Yeyg initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top&P&A&Grow&next&Name&Width&Ready&Apart) &_).
intros h ix _ N Ri;assert(ix=next)by(apply(Ya7 t h top ix next(YaQ t h ix Ri)(YaQ t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(Yf1Q s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k(or_introl Z)Seg).
Qed.
End Qb7q.

Module Qb7r.
Import QRc Qd5.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Q95 Qa5.
Theorem Yf1U {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydm s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[YaF]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall p,((exists os fs ws,List.Forall2(YaR s bs)(block_rows++[YaF])os/\List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx p))) ->Yj s bs 72<>Word(Yx p) ->YRa s t(Yx p)) ->
(forall hp top r q,Yo s hp ->Yo t top ->YaB s hp r ->YaB t top q ->
Yj s bs 72=Word(Yx r) ->Yx q=Yx r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Ydm t bs tx buf arr msg owns(YgN s t X).
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest)
(_&top&ps&rs&zs&oldt&fresht&it&Pt&Dt&Bt&Tt&Gt&StrongT&RestT) ((Key&TxCoverage) &Buf&Prefix&Index&Cover)Bs Tx Msg NameEq Peer Reloc.
set(Y:=YgN s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&mark&ys&E&Slot&_).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _(or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(Yj s bs 72=Word(Yx mark))in Field.
destruct(Ybl t bs _ _ YaF Bt Member)as(xs1&qt&ys1&E1&SlotT&_).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _(or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(Yj t bs 72=Word(Yx qt))in FieldT.
pose proof(Bs YaF Member)as Bs72;change(Yj t bs 72=Yj s bs 72)in Bs72.
assert(Eq:Yx qt=Yx mark)by congruence.
assert(CoverMark:forall h q,Ybe t h q ->Yx q=Yx mark ->forall b len,YZ q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(Ya7 t h top q qt Q(YaQ t top qt Rt));congruence).
subst q;exact(Yezv s t hp top X mark qt H Pt Rt Eq(Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(Yzg s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx p))) ->Ybe s hp p ->Ybe t h q ->Yx q=Yx p ->
q=p \/forall b len,YZ q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(Yx p=Yx mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(YFJ s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:Yjr t bs tx msg owns Y)by(exact(Yf0N s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg
(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J))Q Eq))).
refine(conj(conj(Ext _ _ Key)_)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ sp Tr InS)as(us&p&vs&Ex&Fs&_).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(Yj s tx 40=Word(Yx p))in F0.
pose proof(Tx sp InS)as Same;change(Yj t tx 40=Yj s tx 40)in Same.
destruct(Class p q h(or_introl J)P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q[Post|Post].
+apply(CoverMark h q(YaQ t h q Q));congruence.
+assert(EqI:Yx q=Yx ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(YaQ s hp ix Ready)(YaQ t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End Qb7r.

Module Qb7s.
Import QRc Qd5.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Q95 Qa5 Qb7r Qara.
Theorem Yf1V {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydm s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[YaF]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall p,((exists os fs ws,List.Forall2(YaR s bs)(block_rows++[YaF])os/\List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx p))) ->Yj s bs 72<>Word(Yx p) ->YRa s t(Yx p)) ->
Yo s cap ->Yoj s cap bo output bs row ->
(exists top q,Yo t top/\Yx q=Yx row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Yoj t top bo output bs q) ->
Ydm t bs tx buf arr msg owns(YgN s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top&new&Pt&Addr&Loc&Ret).
apply(Yf1U s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold Yo in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_& (_&Field0) &_&_&_&Ready&_).
assert(r=row)by(apply(Ya7 s cap cap r row(YaQ s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_&_&_&_&_&ReadyT&_).
assert(q=new)by(apply(Ya7 t h top q new(YaQ t h q Qi)ReadyT);congruence);now subst q.
Qed.
End Qb7s.

Module Qb7t.
Import QRc Qd5.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG Qkj QcF Qb7s Qara Q95 Qah QAy Qay2.
Definition Yf1W {F}(s:state 64 F)bs tx msg b len:Prop:=
(b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/
exists p,b=Yx p/\len=88/\Yj s bs 72<>Word b/\
((exists os fs ws,List.Forall2(YaR s bs)(block_rows++[YaF])os/\
List.Forall2(YaR s tx)tx_rows fs/\List.Forall2(YaR s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:
forallb(Qah.entry_ok(Yag false)Yhh)(functions guestAst)=true/\
keeps_key(Yag false)Yhh(Yh guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf1X {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:
mapped s ->evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydm s bs tx buf arr msg owns X ->
Yb8(Yf1W s bs tx msg)s t ->
Yo s cap ->Yoj s cap bo output bs row ->
(exists top q,Yo t top/\Yx q=Yx row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Yoj t top bo output bs q) ->
Ydm t bs tx buf arr msg owns(YgN s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h&os&fs&ws&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Word:forall p len off,Yf1W s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->Yj t p off=Yj s p off).
{ intros p len off Reg Bound Fit;unfold Yj;apply(Keep p len _ Reg);unfold YB;rewrite Yq by lia;lia. }
eapply(Yf1V s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate||reflexivity.
- destruct storage_index_keeps_account_index as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(Yx p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qb7t.

Module Qb7u.
Import QRc Qd5.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak Qa5 QeG Qkj QcF Qb7s Qara Q95 Qah QAy Qay2 Qb7t Q2o Qbz.
Lemma Yf1Y {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
Yb8(Yf1W s bs tx msg)s t ->YLj s t.
Proof.
intros(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Span&Name&Width&Start&Ready&_)Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF Bl Member)as(xs&mark&ys&E&Slot&W&Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:Yj s bs 72<>Word(Yx ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(Yj s bs 72=Word(Yx mark))in Field.
assert(mark=ix)by(apply(Ya7 s hp hp mark ix(proj1(proj1 G mark Im))(YaQ s hp ix Ready));congruence).
subst mark;change(Yau ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(YFJ s t hp h ix q(YaQ s hp ix Ready)(YaQ t h q R));[congruence|].
intros a C;apply(Keep(Yx ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qb7u.

Module Qb7v.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb7q Qb7u QO3 QEJ Qb7g Qb7h Q2o Qbz QaI Qb9 Qcj Qas QY Qad QbR Qae Qa5 Qaq.
Open Scope N_scope.

Theorem Yf1Z {F}(s t:state 64 F)bs hp top ix next old q:
Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
Yj s bs 72=Word(Yx old) ->YaB s hp old ->
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx next)) ->YaB t top next ->
Yx next=Yx ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
Yj t bs 72=Word(Yx q) ->Ybe t top q ->
(q=old \/Yf1R t q) ->YLj s t ->Ysh s bs ->
Ysh t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)) ->YaB t h st ->st=next).
{ intros h st N R;apply(Ya7 t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0&P0&Ra0&Na0);unfold Yo in P0,P;rewrite P in P0;injection P0 as<-.
apply Yf0z;apply(Yf10 s t hp top ix a next Ra0 Rnext Loc Move).
exact(Yf0z a ix(Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yx r=theWord(Yj t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Ya7 t h top r q(YaQ t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yf0z;apply(Yf10 s t hp top ix old next Rold Rnext Loc Move).
apply Yf0z;apply(Block hp ix old P Nx Rx Rold);change(Yx old=theWord(Yj s bs 72));now rewrite Read.
Qed.
End Qb7v.

Module Qy4.
Import QRc Qd5.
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
Import Qas0 Qaq QaH Qad QZ Qas QaO QbO Qco QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QauT QatD QauM QauR Q0Y QatC QauG Qem Qdf Qe9 Q6u Qb2 QJc Qas7 QEt Qauc Qasb Qjw Qxb QdT.
Open Scope N_scope.
Import Qayo QaR QCE QaW Qbb QaQ Qbt QaH Qez Qar Qaty Qem QbA Qbd QaI QdA QnQ Qe9 Qb9 QY Qcj Qbs QqK Q1x Qayp Qayq Qays Qaud QN1 Qhv Qkp QauM QiC QPU Qayt QauS QhV QbR Qayr Qah Qic Qd7 Qty Qayv QaA QkI QeH QYf Qb63 QawE Qiz QeA Qa2 Qeu QfF Qb64 Qb65 QfH Qb66 Qjz QBf Qb79 QXz Qb7I Qb7J QGO Qb7K Qvo Qb59 QV4 QSj Qak QCn QzK QO3 Qb7n Qb7v QBh Qb7d Qbz Qkj.
Definition Y4b {F}(s:state 64 F)(bs:word 64):=
forall h ix,Yo s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s h ix ->w2n bs<=w2n(Yx ix).
Definition YkA {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdN s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X s dir packet) /\
named_storage_index_covered s X/\Ysh s bs/\Y4b s bs.
Lemma Yf1a {F}(s t:state 64 F)bs:
Yro s t ->Y4b s bs ->Y4b t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0&H&G&Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma Y5k {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl t=Yl s ->YkA s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YkA t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Cov&Sep&Floor);pose proof(YCW s t E)as O.
exact(conj(YIs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(Yf1M s t X X O(fun _ _ A=>A)Cov)(conj(YK4 s t bs E Sep)(Yf1a s t bs O Floor)))).
Qed.
Theorem Yf1b {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
YkA s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YdN t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ylu X t dir packet) ->
Ydm s bs tx buf arr msg owns X ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Yb8 X s t ->
YkA t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Initial&Cov&Sep0&Floor0)Done(_&Buf&Prefix&Index&Cover)Nt Nf Keep.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Origin:Yro s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(YFJ s t hp top st q(YaQ s hp st Rst)(YaQ t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(Yf1M s t X X Origin(fun _ _ A=>A)Cov)(conj _(Yf1a s t bs Origin Floor0)))).
apply(Yf1H s t bs Origin);[|exact(Yf1I t bs tx msg fence first owns(proj1 Done))|exact Sep0].
destruct(Yzg s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ YaF B Member)as(xs&row&ys&Er&Bound&_).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:YaB s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(Yf0K s t hp bs row ix W H Rdy Ready(proj2 Bound)Name _ Nf _ _ CW top q P R Select).
- unfold Yj;destruct(Cover hp os fs ws H Bl Tr Warm Gr(bs+n2w 72)%w ltac:(left;unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia))as(b&len&O&C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qy4.

Module Qy6.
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
Import Qae Qcj Qkj Qaq QaQ Qac QbR QaI Qad Qy4 QRc QV4 Qb9 QlS Qd5 QGO Qvo QSj QBh Qjz QiC QkX Qbb QaW Qbd Qas QY QZ QaH.

 
Definition Yj8 {F}(s:state 64 F)(bs tx buf arr:word 64):=
forall hp old fresh ix,Yo s hp ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->Ybe s hp r) ->
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
w2n arr+128<=w2n(Yx ix) /\Yav(YL8 bs tx(old++fresh))ix/\
Yav(fun b len=>b=buf/\len=64)ix.

Lemma YLP {F}(s t:state 64 F)bs tx buf arr:
Yl t=Yl s ->Yj8 s bs tx buf arr ->Yj8 t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(Yo(Yl t)hp)in H;
change(List.Forall2(YaR(Yl t)bs)(block_rows++[YaF])old)in B;
change(List.Forall2(YaR(Yl t)tx)tx_rows fresh)in T;
change(FLOOKUP(globals(Yl t))(Yag true)=Some(ValWord(Yx ix)))in G;
change(YaB(Yl t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(Yl s)=memaddrs(Yl t));now rewrite E)).
assert(Be:be s=be t)by(change(be(Yl s)=be(Yl t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(Yl s)=memory(Yl t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yly t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Lemma Ysz {F}(s:state 64 F)h1 h2 base specs xs ys:
List.Forall2(YaR s base)specs xs ->List.Forall2(YaR s base)specs ys ->
(forall r,List.In r xs ->Ybe s h1 r) ->(forall r,List.In r ys ->Ybe s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaR s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya7 s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));
destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yj in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma Y3H {F}(s t:state 64 F)base specs xs(len:N):
memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) ->
(forall a,YB base len a ->memory t a=memory s a) ->
List.Forall2(YaR s base)specs xs ->List.Forall2(YaR t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M&G) &W)X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold Yj in*;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold YB;rewrite Yq by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.

Lemma Yf1c:forall spec,List.In spec(block_rows++[YaF]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows YaF List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yf1d:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

 
Theorem Yf1e {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
memaddrs v=memaddrs u ->be v=be u ->Yb8 X u v ->
YkA u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydm u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->
Yj8 u bs tx buf arr ->Yj8 v bs tx buf arr.
Proof.
intros D Be Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
 
assert(Eix:ix=st).
{ apply(YFJ u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
 
destruct(Yzg u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
unfold Yo in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as<-.
assert(LCell:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b&n&Xb&C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(YaR v bs)(block_rows++[YaF])os).
{ refine(Y3H u v bs _ os 80 D _ Yf1c _ Bl);[pose proof(w2n_lt Yz);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaR v tx)tx_rows fs).
{ refine(Y3H u v tx _ fs 72 D _ Yf1d _ Tr);[pose proof(w2n_lt Yz);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybe v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yly u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(Ysz v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(Ysz v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End Qy6.

Module Qb7w.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb4J Qy6 Qcj Qb9 Qas Qbb QaW Qbd QaI Qae QbR Qad Qcl Qbs.

 
Theorem Yf1f {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
Yetc s bs pl rows n bo arr tx log region buf segments records zones ->
(exists hp old fresh,Yo s hp/\List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\YdP s hp(Ydi(Ybq bs pl rows n log bo arr region tx)tx)(old++fresh)) ->
Yj8 s bs tx buf arr.
Proof.
intros Sep(hp&old&fresh&H&B&T&G)hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold Yo in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r&Name&_&S1&Ready&S2&S3&_).
assert(ix=r).
{ apply(Ya7 s hp hp ix r(YaQ s hp ix I')(YaQ s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->Ybe s hp q)by(intros q Iq;exact(YaQ s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(Ysz s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(Ysz s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qb7w.

Module Qb7x.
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
Import Qae Qcj Qkj Qaq QaQ Qac QbR QaI Qad Qy4 QRc QV4 Qb9 QlS Qd5 QGO Qvo QSj QBh Qjz QiC QkX Qbb QaW Qbd Qas QY QaH.

Import Qbj Qy6 QaR Qyk Qb7w Qb5T Qb4V Qar Qbz Qa5 QZ.

 
Definition Yf1g {F}(s:state 64 F)bs tx buf arr(fence:word 64):Prop:=
Yj8 s bs tx buf arr/\
exists hp ix,Yo s hp/\
FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) /\
YaB s hp ix/\
forall b len,YZ ix b len ->w2n b+len<=w2n fence.

Definition YC1 {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=
Y7 s bs tx msg fence first owns/\
YEX s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
Yf1g s bs tx buf arr fence.

Lemma Yf1h {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
YSK bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned&hc&parts&records&zones&Dir&Snap& (Acc&Stor&Apart) &Floors&Bound&Regions& (Reads&Upper)).
split;[now apply YBM|].
split.
- apply YeFY;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os&fs&B&T&G&_).
split;[exact(Yf1f s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones Stor
(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix&Name&_&_&Ready&_).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.

Lemma Yf1i {F}(u v:state 64 F)bs tx buf arr msg fence first owns:
Y7 u bs tx msg fence first owns ->
Yf1g u bs tx buf arr fence ->
memaddrs v=memaddrs u ->be v=be u ->
(forall h,Yo u h ->Yo v h) ->
FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->
(forall h,Yo u h ->forall a,w2n a+8<=w2n h ->
(w2n a+8<=w2n msg+176 \/exists b len,YB b len a/\
forall c k,owns c k ->YU c k b len) ->memory v a=memory u a) ->
Yf1g v bs tx buf arr fence.
Proof.
intros(hu&os&fs&ws&Hu&Al&Max&BsFit&TxFit&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_)
(P&h&st&H&Nx&Rst&Upper)D Be Hp Nt Keep.
assert(h=hu)by(unfold Yo in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:YaB v hu st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF u v hu hu _ _ _(table_lanes st)_ Live(N.le_refl _)W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YB in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(Ya7 v hp' hu ix st(YaQ v hp' ix I')(YaQ v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Keep;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcA u hu _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(YaR v bs)(block_rows++[YaF])os).
{ refine(Y3H u v bs _ os 80 D _ Yf1c _ Bl);[pose proof(w2n_lt Yz);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaR v tx)tx_rows fs).
{ refine(Y3H u v tx _ fs 72 D _ Yf1d _ Tr);[pose proof(w2n_lt Yz);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybe v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yly u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(Ysz v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(Ysz v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.

Import QAS.
Lemma Yf1j {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
Yl t=Yl s ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E(T&C&S).
destruct(YeHq s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yf1i s t bs tx buf arr msg fence first owns T S).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros h H;change(Yo(Yl t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(Yag true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qb7x.

Module Qb7y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qkf Qar Qoy Qu1 QaR Qyk Qaq Qbs QbR.
Theorem Yf1k {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Yo s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Y7 s bs tx msg fence first owns ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Y7 t bs tx msg fence first owns/\YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp&os&fs&ws&Hp&Al&Max&BsT&TF&FM&MT&TH&_&_&_&_&_&_&_&Bounds).
assert(E:top=hp)by(unfold Yo in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(YFz s t bs tx msg fence first hp hp owns Tables Hp Ptr Al(conj(N.le_refl _)Max)B T D Byte Old).
- apply(Yeca s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia)BsT);try assumption.
*apply Keys;right;right;right;now left.
*apply Keys;right;right;right;right;now left.
Qed.
End Qb7y.

Module Qb7z.
Import Qb5O QhB QpV Qb5P Qb5H QaC.
Import Parameters.
Import QmT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qd1 Qwb QIe Qpk QoR QaX QU QY QcW QaA Qar QbR Qad Qah Qac QN QJ Qaf QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb5Q Qb5V Qb5T Qab Qcu Qse QDR QeG Qah QIe Qwb QaJ QaX QaL.
Local Example dispatch_keeps_storage_name:
keeps_key(Yag true)Yhh YA=true.
Proof. vm_compute;reflexivity. Qed.

Import Qcu Qpk QY Qb5w Qee QmF QZ Qvw Qb7x QaR Qb7y Qb5X.
 
Theorem Yf1l {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):
let G:=YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
let Live:=Yg1 bs pl rows n bo arr tx log buf address msg fence first lo in
let Exit:=Yevy bs pl rows n bo arr tx log buf address msg fence first lo in
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Live s ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->G s ->Q s ->Ycj s ->
(forall x y,memory y=memory x ->Q x ->Q y) ->
(forall x y hp,reached driver s YA x ->evaluate(YA,x)=(None,y) ->Yo x hp ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) ->
(forall x y,reached driver s Ybv x ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->lower<=clock y ->Yew5 s x y ->~YewM x ->G x ->Ycj x ->
Q x ->Live x ->((G y/\Q y) /\Exit y) /\(Ya y(strlit "go")(n2w 0) \/Ycj y/\Live y)) ->
(forall x y(op:word 8),reached driver s YA x ->
eval x Yaq=Some(ValWord(w2w op)) ->~YeJ x op ->evaluate(YA,x)=(None,y) ->
lower<=clock y ->G x ->Ycj x ->Q x ->Live x ->(G y/\Q y) /\Ycj y/\(~Yevn x ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t/\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(Yew7 s t rv lower(fun u=>G u/\Q u)Live Result
(YxP bs pl rows n bo arr tx log buf address msg fence first lo)
(Yevz bs pl rows n bo arr tx log buf address msg fence first lo)
(fun _ L=>or_introl L)M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx&Qx);split;[exact(Yf1j x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(Yl y)=memory(Yl x));now rewrite Frame|exact Qx].
- intros x(((hp&os&fs&ws&H&A&Max&_) &_) &_);exists hp;auto.
- intros x y hp At E H Keys Words((Tables&Catalog) &Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h&os&fs&ws&Ptr&A&Max&_).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C&St).
destruct(Yf1k x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yf1i x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+intros p P;unfold Yo;rewrite Keys by(cbn;tauto);exact P.
+exact(Yap _ _(proj1 system_keeps_builder_globals)(YA,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
- intros x y At Done E Time Origin(((Gx&Qx) &Sx) &Lx).
destruct(classic(YewM x))as[(Kind&Epi)|Other].
+assert(Frame:forall ep,evaluate(Qd1.epilogue_call,x)=(None,ep) ->Yl ep=Yl x).
{ intros ep;destruct Epi as[Clean|(w&Snap&Count)];[exact(YdDw x ep(YP _ _(proj1 M)_ _ At)Clean)|
exact(YdEB x ep w(YP _ _(proj1 M)_ _ At)Snap Count)]. }
destruct(Yew8 x y Done Frame Kind E)as(ep&Same&Exit).
split;[|left;exact(YbMM ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(Yl ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(YxP bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T&C&St).
destruct(YewL x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns
(path_mapped _ _ _ _ M At)T C Done Frame Kind E)as(T' &C' &Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Me:mapped ep)by(change(mapped(Yl ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)Ypc=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(Yap k(fun _=>false)_(Ypc,ep)(proj1 Me)Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(Yf1i x y bs tx buf arr msg fence first owns T St Dom Byte).
*intros h H;unfold Yo;rewrite K by reflexivity;exact H.
*apply K;reflexivity.
*intros h H a _ _;now rewrite Mem.
+destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy&Ry) &Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy&Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx&Qx) &Sx) &Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ&Sy&Next).
split;[exact(conj GQ Sy)|].
exact(Yew1 bs pl rows n bo arr tx log buf address msg fence first lo Before After x y(path_mapped _ _ _ _ M At)E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx&Qx) &Sx) &Lx).
exact(Yew4 x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After(path_mapped _ _ _ _ M At)Fetch E(proj1 Gx)Sx Lx
(fun _ No=>False_rect _(No Priced))).
Qed.
Definition Yru {F} msg tx(s:state 64 F):Prop:=
Ybz s msg/\YbY s tx.

Lemma Y7I {F} msg tx(x y:state 64 F):memory y=memory x ->Yru msg tx x ->Yru msg tx y.
Proof.
unfold Yru,Ybz,YbY,Yj;intros E;now rewrite E.
Qed.

Lemma Yf1m {F}(x y:state 64 F)bs tx msg fence first owns hp:
Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
Y7 x bs tx msg fence first owns ->Yru msg tx x ->Yru msg tx y.
Proof.
intros Hp Keep(h&_&_&_&H&_&_&_&Tx&Fence&Msg&Bound&_)(Warm&Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as<-.
pose proof(w2n_lt hp).
split.
- apply(Yrj x y msg ltac:(lia));[intros a[_ End];apply Keep;lia|exact Warm].
- apply(YhD x y tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
Qed.
End Qb7z.

Module Q6O.
Import QaR Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcW Qar QaF Qai Qaa Qac QaL QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5 QaF Qcc QbV QaA Qad Q0f.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qaw3 QfP QbG Qb7z Qbs.
Definition Yf1n {F} pl bo(x y:state 64 F):Prop:=
forall a,YgS pl bo a ->memory y a=memory x a.
Definition Yf1o {F}(sys:state 64 F)lower pl bo:Prop:=
forall s t child,reached body sys prepared s ->YF s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
Yf1n pl bo s t.

Lemma Yf1p {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
Y7 s bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
Yo s hp ->forall a,YgS pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit)Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as<-.
assert(C:forall b len,Ybq bs pl rows n log bo arr(builder buf)tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len(or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(YA2 bs pl rows n log bo arr(builder buf)tx a ltac:(lia)ltac:(lia)Early)
as(b&len&R& (_&End)).
pose proof(C b len R);lia.
Qed.

Theorem Yf1q input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->
reached QG.entry_call start Yas out ->reached Yas out body sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbP sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->
Yf1n pl bo head last ->Yf1o sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(YeHn input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child
D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)
as(x&y&r&Site&E&Back& (tx&log&buf&dir&floor&msg&fence&first&packet&stop&Tables&Cat) &Words).
assert(x=head)by(exact(YWM sys x head
(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Sys))
(Yn _ _ _ _ _ _ At Site)Scope));subst x.
rewrite Drive in E;injection E as _<-.
pose proof Tables as(hp&_&_&_&Ptr&_&Top&_).
change(w2n Yz)with scratchStart in Top.
intros a H;pose proof(Yf1p head bs pl rows n bo arr tx log buf msg fence first packet stop hp(YBM head bs tx msg fence first _ Tables)Ptr a H).
change(memory(Yl t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Q6O.

Module Qb80.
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
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam QFN QT7 Qac Q8O Qp8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import Qp8 QcK QqZ Qq2 QaS Qgh ProtectedGlobal Qdo Qys.
Import Qab Qaa QaNQ QaCo QuX QcG QfM Qcb QaKR Qau QiY Qe6 QqF QahU QahV QcB Qan Qa3.
Import alignment.
Import Qh8 Qjb Qawt QahU.
Example target_startup_checks:
forallb(YaG YuH Y1c)(functions guestAst)=true/\
forallb(YaG YuH writer_family)(functions guestAst)=true/\
forallb(entry_ok Yee YeL1)(functions guestAst)=true/\keeps_key Yee YeL1 YDZ=true/\
excludes_site YcEo YcEn YDZ=true/\YjS[]YDZ=true/\YhI YDZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf1r {F}(s t u:state 64 F)p:
mapped s ->Y8 s ->evaluate(YQh,s)=(None,t) ->
reached YDZ t p u ->YuH p=true ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL3 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yak _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym9 YDZ t(w2n key+128)Ct _ YuH Obs Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Local Lemma Yf1s(p q:prog 64):YuH(Seq p q)=YuH(Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:
code e=Yi ->YuH(Seq p Skip)=false ->excludes_site YuH Y1c p=true ->YuH target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Yf1s,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 target_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>negb(YuH(Seq a Skip)) &&excludes_site YuH Y1c a&&arena_check Yy0 a)xs=true ->
mapped e ->Y8 e ->YuH p=true ->reached(YPs xs)e p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YRT e(List.app xs[YQh])))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before YQh YDZ e u p(proj1 M)eq_refl eq_refl Mark Path)as(t&Run&R).
destruct(Yf1r e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yak _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(YPs rest)e u p(proj1 M)Off No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(YvZ Yy0 YIj _ Good e mid None M A Run Logic.I)Mark R)
as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf1t {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YuH p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5n start))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YfX(YPs Y7q))en p u)in Tail.
destruct(target_action_before YfX _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(target_spine_install Y7q mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(YxV en mid M Base Mem)Mark Rest)
as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5n,YRT;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem Yf1u {F}(start s t:state 64 F)key ret:
List.In key YtX ->mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YAe s ->evaluate(YAe,s)=(Some(panSem.Return ret),t) ->
forall kb,FLOOKUP(globals(Y5n start))Yee=Some(ValWord kb) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcR9 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcR6 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(Yrs _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YBN(YcR7 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuH(Seq(Ylk key 24)(YcR8 key))=true)by(unfold YuH;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(Yf1t start u _ M B Chosen Reach)as(kb0&_&_&K0&_&base&H0&Below&_).
rewrite InitKey in K0;injection K0 as<-.
unfold Yo in H;rewrite H in H0;injection H0 as<-.
destruct(YaD(Ylk key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysj u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yap _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|exact Below].
Qed.

Import QaRV QpH Qfs Qah.
Theorem Yf1v {F}(start s:state 64 F)key cell:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)s ->
List.In key YtX ->FLOOKUP(globals s)key=Some(ValWord cell) ->
forall kb,FLOOKUP(globals(Y5n start))Yee=Some(ValWord kb) ->
w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(YcbK start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Yf1u start u v key ret K M Base At Run kb Init)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yak _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),
(f_equal(@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb80.

Module Qb81.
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
Import QbK Ql3 Qvt QT Qah Qau QT7 Qax QaT Qaj QcG Qa9 Qawt Qbk Qbl Qa1 Qcb QcT QQ Qab Qaf Qao QJ QfC QaS QbH QbE Qaa Q8O Qjb QN QG QjX QeL Qdb Qad Qam Qay Qav Qani.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YQc(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input")
|_=>false end.
Example input_key_marks:
forallb(YaG YQc Y1c)(functions guestAst)=true/\
forallb(YaG YQc writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf1w {F}(s t u:state 64 F)p:
mapped s ->Y8 s ->evaluate(YQh,s)=(None,t) ->
reached YDZ t p u ->YQc p=true ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL3 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yak _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym9 YDZ t(w2n key+128)Ct _ YQc(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.

Lemma Yf1x {F} p q(e u:state 64 F)target:
code e=Yi ->excludes_site YQc Y1c p=true ->YQc target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 input_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma Yf1y {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YQc Y1c a&&arena_check Yy0 a)xs=true ->
mapped e ->Y8 e ->YQc p=true ->reached(YPs xs)e p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YRT e(List.app xs[YQh])))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf1x YQh YDZ e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(Yf1w e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yak _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf1x a(YPs rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(YvZ Yy0 YIj _ Good e mid None M A Run Logic.I)Mark R)
as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YRT;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf1z {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YQc p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5n start))Yee=Some(ValWord key) /\
FLOOKUP(globals u)Yee=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YfX(YPs Y7q))en p u)in Tail.
destruct(Yf1x YfX _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(Yf1y Y7q mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(YxV en mid M Base Mem)Mark Rest)
as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5n,YRT;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qb81.

Module QCG.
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
Import Qge QaB QaHE Qb81 QCM QaXH Qb5 QcX QbV Qb0 QY QT Qah QU QaNG QaV4 QaVB QbC Qau QT7 Qan QZ Qaj Qaf9 QaM Qa9 Qb1W QaVA QaUe Qb1Q QaX2 Qawt Qbk Qbl QaHb QaHe QaUj QdE QaUo Qcb QaY Qbx Qk2 QaUg QaUf QQ Qab Qai QdR Qb5h Qa0 Qaf QaYz QaHg QJ QaS QaYi Qjb QN QaW2 QaVC QaYj QaW3 QaVj QaVk QaW4 QhQ QG Qad QaHx QgR Qay Q7I Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition YLv {F}(start:state 64 F)(si:word 64):=
forall kb,FLOOKUP(globals(Y5n start))Yee=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygn d ->evaluate(Ygn,d)=(None,c) ->reached YnH c p u ->Yd3 p=true ->
exists si pl fin key b,YLv start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxj(memory b)pl/\Y9d b pl fin/\Y8 b/\Yb4 b Yc8 Yc7 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjl input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciD input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjs c u p si(w2n fin)Mc Si Floor Path Mark)
as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yak _ _ Post YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciG h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciE _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3H input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ D).
destruct(YciW start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc33 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAI si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(Yck8 _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(Yf1z start d Ygn M Base eq_refl At)as(k0&_&_&K&_&lim&Hlim&Fits).
rewrite Kb in K;injection K as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciI h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxl input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxm(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjT c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaL in*;rewrite Gb;exact AtArena|split;[unfold Yb4 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEs start d Ygn M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(Ygn,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yak _ _(proj1 mpt_scratch_checks)YnH c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ycik input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycik input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yem u ->
exists si pl(fin bs:word 64),YLv start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\
w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\Ycxj(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd3 Yem=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjr HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmE b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Ysp v(w2n fin)Yc8 Yc7 out)by(unfold Ysp;change(Ysp b(w2n fin)Yc8 Yc7 out);unfold Ysp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmG v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycms h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ycmt db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxp z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmu z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmv last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(Ycxm(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->
reached QG.entry_call start goal t ->Ya t(strlit "si")si ->
exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeF _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Yl6 _ _ _ _ _ _ _ U Frame(YP _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem Yf20 input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ym4 s ->Ya s(strlit "si")si ->YLv start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeF _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Ycps input ctxt s0 k st D Reach)
as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yy6 t ->Ya t(strlit "si")si ->YLv start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeF _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YP _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2j)Yoo s Yy6 t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2j(Ykz "execute_block")Yaul Yy6)by(exact(proj2(proj2 U))).
rewrite(Yl6 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }

unfold Ya in S;rewrite SiT in S.
destruct(YeF _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YJK,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbC _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(Yf20 input ctxt s0 k v si D At S).
Qed.
Theorem Yf21 input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\YLv start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YeF _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached YiK en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yejm input ctxt s0 k en lower D U P ltac:(pose proof(YaE _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0075.Qb1W.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeF _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg0 _ _ _ V)as(w& ->);destruct(YKK en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate Yi guestAst.

Theorem Yf22 input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\YLv start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeF _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YMB _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(Yf21 input ctxt s0 k lower out pl D U P Visit).
- pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QCG.

Module Qb82.
Import QT Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf Qad QJ Qac QN QG QQ Qaj Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import QpH QaRV QqF Qc1 QT7 Qawt Q8O Qai4 QdJ QdE Qjp Qxa QayR QayS Qb80 QCG QhQ Qau.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition Yf23 {F}(head:state 64 F)(a:word 64):=
(forall ws,FLOOKUP(globals head)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall kb,FLOOKUP(globals head)Yee=Some(ValWord kb) ->w2n kb+128<=w2n a).

Local Definition Yf24(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx")
|_=>false end.
Local Example fresh_observed:Ydug Yf24=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yf25 input ctxt s0 k sys p head a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys p head ->
(Yf23 head a<->YhA start a/\YLv start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae guestAst _ s0 D)as Base.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite YE5;constructor]. }
destruct(YGG start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb&_&_&Init&Ksys&_).
destruct(Ydui start sys Yf24 Qc1.fresh_tx_call M Base(YGx _ _ D)fresh_observed eq_refl Fresh)
as(ws&Hp&Wsys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
pose proof(YP _ _(proj1 M)_ _ Sys)as C.
assert(Key:FLOOKUP(globals head)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)Yhq=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _ C
(eq_refl:keeps_key Yhq YJ7 body=true)Path));exact Wsys. }
split;intros(W&K);split;intros x X.
- unfold Yo in Hp,X;rewrite Hp in X;injection X as<-;exact(W _ Work).
- rewrite Init in X;injection X as<-;exact(K _ Key).
- rewrite Work in X;injection X as<-;exact(W _ Hp).
- rewrite Key in X;injection X as<-;exact(K _ Init).
Qed.

Theorem Yf26 input ctxt s0 k sys p head key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys p head ->
List.In key YtX ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
Yf23 head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qau.Yae guestAst _ s0 D)as Base.
apply(proj2(Yf25 input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(Yf1v start sys key cell M Base Site K Bind)].
destruct(YcbK start sys(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Ydax start u v key ret K M Base(YGx _ _ D)At Run)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y16 in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yak _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)),
(f_equal(@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb82.

Module Qb83.
Import Qb82 Qaq QaR Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcW Qar QaF Qai Qaa Qac QaL QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5 QaF Qcc QbV QaA Qad Q0f.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qaw3 QfP QbG Qb7z Qbs QcB Qan Q6O.

 
Definition Yf27 {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=
YgS pl bo a \/
(w2n a+16<=w2n pl/\w2n a+8<=w2n bs/\w2n YG<=w2n a/\
Yf23 head a/\
forall nib,FLOOKUP(globals head)YaH=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma Yf28 {F}(head:state 64 F)bs pl rows n log bo arr region tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->Yf27 head bs pl bo a ->
exists b len,Ybq bs pl rows n log bo arr region tx b len/\YB b len a.
Proof.
intros P B[E|(_&End&Low&_)].
- exact(YA2 bs pl rows n log bo arr region tx a P B E).
- exists(n2w 88:word 64),(w2n bs+80-88);split.
+right;right;right;right;right;split;reflexivity.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.

Lemma Yf29 {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
Y7 s bs tx msg fence first
(Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
Yo s hp ->forall a,Yf27 head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a[E|[L _]].
- exact(Yf1p s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End Qb83.

Module Qb84.
Import QaR Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QcW Qar QaF Qai Qaa Qac QaL QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qb5 QaF Qcc QbV QaA Qad Q0f.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qaw3 QfP QbG Qb7z Qbs Q6O Qb83.

Definition driver_orders {F} bs pl bo msg tx(head s:state 64 F):Prop:=
Yru msg tx s/\
forall a,Yf27 head bs pl bo a ->memory s a=memory head a.




Lemma Yf2A {F} bs pl bo msg tx(head x y:state 64 F):
memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E(Q&K);split;[exact(Y7I msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma Yf2B {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
let owns:=Yah(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
Yo x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
Y7 x bs tx msg fence first owns ->
driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G(Q&K);split;[exact(Yf1m x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a(Yf29 head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qb84.

Module Qb85.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QlP QaR QoX.
Theorem Yf2C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop):
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s(owner_record o bs tx msg)row r ->Ybe s hp r ->
YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Cover(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yx r))by(congruence).
pose proof(YvG s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXt s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(Yly s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd4v s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.

Theorem Yf2D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop):
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s(owner_record o bs tx msg)row r ->Ybe s hp r ->
YCB s r) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(Yf2C s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_&Field) &_);rewrite Slot in Field;injection Field as Addr.
assert(Arg:Ya s(strlit "t")(Yx r))by(congruence).
exact(proj1(Yd5u s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qb85.

Module Qb86.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qd7 Qmt Qic Qbs QaW Qem Qkp Qdf Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP Qbt QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ.
Local Opaque evaluate Yi.
Theorem Yf2E {F}(s t:state 64 F)hp tx old fresh owns r spec ret:
YcY s hp owns(old++fresh) ->List.NoDup(map Yx(old++fresh)) ->
List.Forall2(YaR s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->
YaR s tx spec r ->~List.In(record_offset spec)[8;24;40;56] ->
(forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx q)) ->YaB s hp q) ->
owns tx 72 ->w2n tx+72<=dimword 64 ->code s=Yi ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yj t tx i=Word(Yx q)) ->YaB t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(YvG s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i[8;24;40;56] ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply Writes;apply(Yd4u r tx 72).
- intros b len d size[-> ->]Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold YB;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx q)).
{ destruct Case as[I|(i&I&Slot)];[now left|right;exists i;rewrite<-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:Yx r<>Yx q).
{ intros Eq;destruct Pre as[I|(i&I&Slot)].
- apply(NoDup_app_disj(map Yx old)(map Yx fresh)ND(Yx q));[now apply in_map|rewrite<-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite<-(Ye9Q s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_&At) &_).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(Ye9R(Ye9P s tx)(map record_offset tx_rows)_ _ Fnd(in_map _ _ _ Spec)L).
unfold Ye9P;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base&Width&Wide&Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfF s t hp hp _ _ _(table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(Yd4u r b n a);[|exact Cell].
intros d sz p m[-> ->]Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End Qb86.

Module Qb87.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QU Qje QdV QlP Qkk QaI QbR QkI Qdf QmQ QkX Qa5 Qad Qaq Qas QbA QQ QN QT Qaf QJ ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example delete_catalog_keys_checked:
forallb delete_keeps[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yf2F {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:
mapped s ->YcM s hp dir segments records zones ->
Y4J s hp dir segments records zones ceiling ->
Yt2 segments records zones r ->List.In r members ->
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->
YaB s hp index ->Yav(YL8 bs tx members)index ->
Ybe s hp r ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YcM t hp dir segments records zones/\YaB t hp index/\
FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)) /\
Y4J t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(YvG s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed&Body);exact(Yap _ _ Closed(_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P&N&Floor&Bounds&Table&Cat).
assert(Ptr:Yo t hp).
{ unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,Yeo s hp dir segments records zones p n ->forall a,YB p n a ->memory t a=memory s a).
{ intros p n Piece a[Lo Hi];apply Writes;intros(b&len&Seg&L&U).
destruct(Sep b len Seg)as(Cov&Ra&Za).
pose proof(YBW s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold YU in*;lia. }
assert(Ix:YaB t hp index).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece[Lo Hi];apply Writes;intros(b&len&Seg&Lw&Up).
assert(B:YL8 bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold YU in*;lia. }
assert(K:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;right;now left).
split.
- exact(Ypj s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(YeFW s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End Qb87.

Module Qb88.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QTE QHQ Qaav QaJT Qaaw Qaax QCJ QSI QoX QlS Qab0 QPj QsB Qoe Qcp QlW Qkk QB1 Qip QFE QgM.

 




Lemma Yf2G:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yf2H {F}(P:state 64 F->Prop):
(forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->
forall s t,P s ->evaluate(YSx,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Ps E;change(evaluate(While YMS truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s YMS)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as<-;exact Ps];destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s))as[[o|]u]eqn:B.
- pose proof(YuI truncate_body Yf2G _ _ _ B)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u Ps B)E).
Qed.

Theorem Yf2I {F}(s t:state 64 F)hp r ret:
mapped s ->Ya s(strlit "t")(Yx r) ->YaP s hp r ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
YaP t hp r/\YvJ(YDH r)(memory s)(memory t) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,Yh guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq YSx(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh&e&q&Sh);rewrite Sh in Run.
destruct(YdNO _ _ _ _ _ _ _ Run ltac:(discriminate))as(val&u&_&_&Body& ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(YK5 _ _ _ _ _ Body)as[Loop|(m&Loop&Ret)].
{ exfalso;change(evaluate(While YMS truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(Yb98 _ _(YuI truncate_body Yf2G)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y/\Ya y(strlit "t")(Yx r) /\YaP y hp r/\
YvJ(YDH r)(memory s)(memory y) /\memaddrs y=memaddrs s/\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(YhG s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My&Ty&Ry&Wy&Dy&By)B.
assert(Rd:YaP(dec_clock y)hp r)by(apply(Yh3 y _ hp r);[unfold Yl,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(Yd63(dec_clock y)z hp r My Ty Rd B)as(Loc&Rz).
destruct(YaXx(dec_clock y)z(proj1 My)B)as(_&ret' & (args&ls&sh' &en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(Yh3 _ en hp r At Rd)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(YvG en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz&_&Bz&_).
split;[exact(YQ _ _ _ _ B My)|split;[unfold Ya;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal(@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal(@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(Yf2H P Step s1 m P1 Loop)as(_&_&Rm&Wm&Dm&Bm).
destruct(Ydij _ _ _ _ Ret)as(Mu&_).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du&_&Bu&_).
split;[|split;[|split]].
- apply(YhG m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.

 
Theorem Yf2J {F}(s t:state 64 F)hp owns prefix r suffix ret:
let members:=prefix++r::suffix in
mapped s ->Ya s(strlit "t")(Yx r) ->YaP s hp r ->
YcY s hp owns members ->List.NoDup(map Yx members) ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
YcY t hp owns members/\YaP t hp r/\memaddrs t=memaddrs s/\be t=be s/\
forall b n a,owns b n ->YB b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(Yf2I s t hp r ret M T Row Run)as(Rt&W&D&B).
pose proof Rt as((_&_&_&Rep) &_).
destruct(Yd4v s t hp owns prefix r suffix Group Unique D B W Rep)as(G&Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End Qb88.

Module Qb89.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QTE QHQ Qaav QaJT Qaaw Qaax QCJ QSI QoX QlS Qab0 QPj QsB Qoe Qb88 Qcp QeP Q94 QgM Qay QAS QlW Qkk QY QpO QU Qah Qxw Qts QkI QkX.

 

Lemma Yf2K {F}(s u:state 64 F)child ti ni tab:
code s=Yi ->Ya s(strlit "child")child ->Yj s child ti=panSem.Word tab ->
evaluate(YVo ti ni,s)=(None,u) ->
exists en z v,Ya en(strlit "t")tab/\Yl en=Yl s/\
evaluate(Yh guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold YVo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(YkV ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(YkV ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as<-.
assert(Ev:table_value=ValWord tab).
{ change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w ti)))=Some table_value)in Tv;cbn[eval]in Tv;rewrite(Ybd s _ _(n2w ti)Child)in Tv.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Tv;destruct(classical_dec _)in Tv;try discriminate Tv.
unfold Yj in T;rewrite T in Tv;injection Tv as<-;reflexivity. }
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

Theorem Yf2L {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->Ya e(strlit "child")child ->
YcY e hp owns members ->List.NoDup(map Yx members) ->
List.In rA members ->List.In rK members ->Yx rA<>Yx rK ->
YaP e hp rA ->YaP e hp rK ->
Yj e child 168=panSem.Word(Yx rA) ->Yj e child 176=panSem.Word(Yx rK) ->
~YDH rA(child+n2w 176)%w ->
evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
YcY t hp owns members/\YaP t hp rA/\YaP t hp rK/\
memaddrs t=memaddrs e/\be t=be e/\
(forall b n a,owns b n ->YB b n a ->memory t a=memory e a) /\
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.Yap k Yevm Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(YK5 _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbC _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf2K e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yl en1));rewrite Fr1;exact M).
assert(RA1:YaP en1 hp rA)by exact(Yh3 e en1 hp rA Fr1 RA).
assert(RK1:YaP en1 hp rK)by exact(Yh3 e en1 hp rK Fr1 RK).
assert(G1:YcY en1 hp owns members)by exact(YU9 e en1 hp owns members Fr1 G).
destruct(Yf2I en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&_&_).
destruct(in_split _ _ IA)as(pa&sa&EA).
rewrite EA in G1,U.
destruct(Yf2J en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1&RAz&Dz1&Bz1&Kz1).
rewrite<-EA in Gz1,U.
pose proof(Yd79 en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yl en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yj u child 176=panSem.Word(Yx rK)).
{ unfold Yj in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yx rK)).
rewrite(W1 _ Keep176);change(memory(Yl en1)(child+n2w 176)%w=panSem.Word(Yx rK));rewrite Fr1;exact SK. }
destruct(YK5 _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbC _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf2K u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite Fr2;exact(YQ _ _ _ _ Run1 M1)).
assert(Fu:Yl u=Yl z1)by reflexivity.
assert(RK2:YaP en2 hp rK)by exact(Yh3 u en2 hp rK Fr2(Yh3 z1 u hp rK Fu RKz)).
assert(RA2:YaP en2 hp rA)by exact(Yh3 u en2 hp rA Fr2(Yh3 z1 u hp rA Fu RAz)).
assert(G2:YcY en2 hp owns members)by exact(YU9 u en2 hp owns members Fr2(YU9 z1 u hp owns members Fu Gz1)).
destruct(Yf2I en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
destruct(in_split _ _ IK)as(pk&sk&EK).
rewrite EK in G2,U.
destruct(Yf2J en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2&RKz2&Dz2&Bz2&Kz2).
rewrite<-EK in Gz2,U.
pose proof(Yd79 en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yl t=Yl w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
assert(Fw:Yl w=Yl z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(YU9 z2 t hp owns members Ft Gz2)|].
split;[exact(Yh3 z2 t hp rA Ft RAz2)|].
split;[exact(Yh3 z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(Yl en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(Yl en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.

 



 
Theorem Yf2M {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->Ya e(strlit "child")child ->
YcY e hp owns members ->
List.In rA members ->List.In rK members ->Yx rA<>Yx rK ->
YaP e hp rA ->YaP e hp rK ->
Yj e child 168=panSem.Word(Yx rA) ->Yj e child 176=panSem.Word(Yx rK) ->
~YDH rA(child+n2w 176)%w ->
evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
YvJ(fun a=>YDH rA a \/YDH rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(YK5 _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbC _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf2K e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yl en1));rewrite Fr1;exact M).
assert(RA1:YaP en1 hp rA)by exact(Yh3 e en1 hp rA Fr1 RA).
assert(RK1:YaP en1 hp rK)by exact(Yh3 e en1 hp rK Fr1 RK).
destruct(Yf2I en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&Dz1&Bz1).
pose proof(Yd79 en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Fu:Yl u=Yl z1)by reflexivity.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yl en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yj u child 176=panSem.Word(Yx rK)).
{ unfold Yj in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yx rK)).
rewrite(W1 _ Keep176);change(memory(Yl en1)(child+n2w 176)%w=panSem.Word(Yx rK));rewrite Fr1;exact SK. }
destruct(YK5 _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbC _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf2K u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite Fr2;exact(YQ _ _ _ _ Run1 M1)).
assert(RK2:YaP en2 hp rK)by exact(Yh3 u en2 hp rK Fr2(Yh3 z1 u hp rK Fu RKz)).
destruct(Yf2I en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yl t=Yl w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
intros a Na.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(Yl en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(Yl en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End Qb89.

Module QmS.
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
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YPB {F}(s:state 64 F)hp r c k:Ybe s hp r ->YZ r c k ->w2n c+k<=w2n hp.
Proof.
intros(_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_))Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YZ,YJQ,YtE in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qas.table_stride in*;lia.
Qed.

Lemma Yf2N {F}(s t:state 64 F)hp owns rows:
YcY s hp owns rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YcY t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready&Apart);split;[|exact Apart].
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo&Hi);apply Keep;pose proof(YPB s hp r b n Ready Seg);lia.
Qed.

Lemma Yf2O {F}(s t:state 64 F)(base:word 64)rows items(bound:N):
(forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->
memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->
List.Forall2(YaR s base)rows items ->List.Forall2(YaR t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D&V) &Sz&St)Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);lia.
+rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.

Theorem YiS {F}(s t:state 64 F)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yz=scratchStart)by(rewrite YEN,YeWY;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yo;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf2N s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf2O s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2O s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf2O s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.




 
End QmS.

Module Qb8A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZU Qbj QaI Qfi Qa5 Qas Qaq Qio QBI QxG Qdj QY Qoe Qb2 Qm9 Qlp Qlj QjO QaBs.
Import alignment.
Import Q5C Qaar Qaat Qaau QWa QsT QaZn QaZi QaZb QaZe QJn QSf QdM QcN QTE QHQ Qaav QaJT Qaaw Qaax QCJ QSI QoX QlS Qab0 QPj QsB Qoe Qb89 Qb88 Qcp QeP QB1 Qkk QOK Qbt QcF QbG Qyk Qty QfH Qly Qd5 QAS QaR QkX QkI Qas Qaq Qbb QaA Qar Qcl Qbs Qbd QaW Qbz QaO QZ Qa5 QY QaH QaQ QJH QmS Qap Qae.
Import Parameters.
Import Qb8 QcA.

 

Lemma Yf2P {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs:
(forall b n,small b n ->big b n) ->YcY s hp big rs ->YcY s hp small rs.
Proof.
intros Sub(Each&Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd&Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.

Lemma Yf2Q(m m':Yyy)rA rK q:
YvJ(fun a=>YDH rA a \/YDH rK a)m m' ->
Yav(YZ rA)q ->Yav(YZ rK)q ->
forall b len cell,YZ q b len ->YB b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c&k&Sa&Ca)|(c&k&Sk&Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold YU,YB in*;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold YU,YB in*;lia.
Qed.

Lemma Yf2R(l:list table_instance)x y:
List.NoDup(map Yx l) ->List.In x l ->List.In y l ->Yx x=Yx y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite<-E;apply in_map;exact Ix.
Qed.

Lemma Yf2S(pre:list table_instance)a b:
List.NoDup(map Yx(pre++[a;b])) ->Yx a<>Yx b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.

Lemma Yf2T(l1 l2:list table_instance)x y:
List.NoDup(map Yx(l1++l2)) ->List.In x l1 ->List.In y l2 ->Yx x<>Yx y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.




 
Lemma Yf2U {F}(s:state 64 F)hp r child:
YH child ->Ybe s hp r ->w2n hp<=w2n Yz ->~YDH r(child+n2w 176)%w.
Proof.
intros(Lo&Hi&_)Rd Lim(c&k&Sg&C1&C2).
pose proof(YPB s hp r c k Rd Sg)as Below.
pose proof YeVO as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite Yq in C1,C2 by exact Fit.
unfold scratchStart in*;lia.
Qed.

 



 
End Qb8A.

Module Qb8B.
Import Qb84 Qb83 Qb82 Qan QcA Qb8 Qcj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QY.
Import asm.
Import QQ Qbz Qad QZ QaI Qa5 Qas Qaq QY.
Import alignment.
Import Qb89 QOK Qbt QcF Qly Qd5 QaR Qas Qaq Qbb QaA Qar Qcl Qbs Qbd QaW Qbz QZ Qa5 QY QaQ Qap.
Import Parameters.
Import Qb8 QcA.
 

Import Qb7x Qy6 Qb8A QIP QmF Qje QmQ QdV QbR Qb9 Qa3.
 
Theorem Yf2V {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Ybz s msg ->YjK s msg 152 ->YjK s msg 160 ->
Ybg s child msg ->
YH child ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\
Ybz t msg/\YjK t msg 152/\YjK t msg 160/\
(forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT&WC&Prot&h&st&H&Nx&Rst&Upper)HO L152 L160(A168&A176)Fr Run.
assert(C168:Yj s child 168=Yj s msg 152)by(rewrite !Ybp,A168;reflexivity).
assert(C176:Yj s child 176=Yj s msg 160)by(rewrite !Ybp,A176;reflexivity).
pose proof RT as(hp&old&fresh&warm&Hp&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&Bo&Bf&Bw&G&U&OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in*.
assert(Layout:Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf2P s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yx wA<>Yx wK)by exact(Yf2S _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.

destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf2R members);[exact U| |exact IA|].
- exact(Yedq s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf2R members);[exact U| |exact IK|].
- exact(Yedq s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yj s child 168=Word(Yx wA))by(rewrite C168;exact S1).
assert(SK:Yj s child 176=Word(Yx wK))by(rewrite C176;exact S2).
pose proof(Yf2U s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf2L s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf2M s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yo t hp)by(unfold Yo in*;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yo t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yo in*;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold YB;rewrite Yq by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->Yj s base off=v ->Yj t base off=v).
{ intros base off len v O Fit Le S;unfold Yj in*;rewrite(Keep base len _ O);[exact S|unfold YB;rewrite Yq by lia;lia]. }
assert(Fbs:YnA s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:YnA s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:YnA s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YB in*;lia]. }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaR t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:Y7 t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->Yx q<>Yx wA ->Yx q<>Yx wK ->
forall b len cell,YZ q b len ->YB b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(Yf2Q _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A&K);unfold Yaa in A,K;unfold Yj in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(Yx wA))in A.
change(w2n(Yx wA)+88<=w2n(Yx wK))in K.
intros a End;apply W;intros[(b&len&Seg&C)|(b&len&Seg&C)];unfold YB in C.
- pose proof(Yre s hp wA b len(proj1 T1)Seg);lia.
- pose proof(Yre s hp wK b len(proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_rollback_child_access)
ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
assert(Preserve:forall ix,YaB s hp ix ->
(forall b len,YZ ix b len ->w2n b+len<=w2n fence) ->YaB t hp ix).
{ intros ix(Base&Wd&Wide&Live)Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes ix)_ Live(N.le_refl _)Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold YB in C;apply Early;lia. }
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:Yj8 t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).

assert(Eo:old'=old).
{ refine(eq_sym(Ysz t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Ysz t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->Yj s msg off=v ->Yj t msg off=v).
{ intros off v Le S;unfold Yj in*;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold Ybz,Yaa in*;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc&segments&records&zones&oldc&freshc&index&Hc&Dir&Boc&Bfc&Grc&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(Eh:hc=hp)by(unfold Yo in*;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(Yvr s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(Yvr s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,Yeo s hp dir segments records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(Ypj s t hp hp dir segments segments records zones Dir M Dt Bt Hpt
(N.le_refl _)(or_introl eq_refl)(Names _(or_introl eq_refl))Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _(or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(YeFW s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:YcY t hp(Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj t tx i=Word(Yx r)) ->YaB t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct C as[O|(i&Ii&Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold Yj in*;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold YB;rewrite Yq by lia;lia]. }
pose proof(Strong r I Cs)as(Base&Width0&Wide&Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:Yx r<>Yx wA)by exact(Yf2T _ _ r wA U I(or_introl eq_refl)).
assert(NK:Yx r<>Yx wK)by exact(Yf2T _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(YfF s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.

Import Q6O Qee Qvw QfP.
Corollary Yf2W {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->YjK s msg 152 ->YjK s msg 160 ->
Ybg s child msg ->YH child ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\
driver_orders bs pl bo msg tx head t/\YjK t msg 152/\YjK t msg 160.
Proof.
intros M Ch Cover Inv((Warm&Fields) &Old)AA AK Links Fr Run.
destruct(Yf2V s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns
M Ch Cover Inv Warm AA AK Links Fr Run)as(Post&WarmT&At&Kt&Early&Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h&_&_&_&_&_&_&_&Tx&FM&_&_&_&_&_&_&_&_&_&Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(YhD s t tx Fields)].
intros spec I;pose proof(YCe spec I);unfold Yj;apply Early;rewrite Yq by lia;lia.
- intros a E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)E)as(b&len&R&Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End Qb8B.

Module Qb8C.
Import Qb84 Qb83 Qb82 Qan QcA Qb8 Qcj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qb7x Qb8B Q6O Qb7z Qap QhE Qb8 QBM QcA QFZ Qrj QQ Qly QaA Qar QaR Qaf Qad QY Qac Qbz.

Import Qcp.
Lemma Yf2X {F}(s t:state 64 F)msg off:
Yl t=Yl s ->YjK s msg off ->YjK t msg off.
Proof.
intros E Link hp H;change(Yo(Yl t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r&Slot&Row);exists r;split;[|exact(Yh3 s t hp r E Row)].
unfold Yj;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Theorem Yf2Y {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->YeT s bound child account storage ->
Ybg s child msg ->YH child ->
evaluate(YhR,s)=(None,t) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\
driver_orders bs pl bo msg tx head t/\YjK t msg 152/\YjK t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YTG s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVp s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:YjK s msg 152).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybp|exact A]. }
assert(AK:YjK s msg 160).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybp|exact K]. }
destruct(Yf2W head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(Yf1j s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(Yf2A bs pl bo msg tx head s en eq_refl Orders)
(Yf2X s en msg 152 eq_refl AA)(Yf2X s en msg 160 eq_refl AK)Links Fr Body)as(Post&Q&AA' &AK').
set(u:=set_locals(locals s)last).
split;[exact(Yf1j last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(Yf2A bs pl bo msg tx head last u eq_refl Q)|exact(conj(Yf2X last u msg 152 eq_refl AA')(Yf2X last u msg 160 eq_refl AK'))].
Qed.
End Qb8C.

Module QvS.
Import Qb84 Qb83 Qb82 Qan QyU Qa3 QcA Qb8 Qcj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qb7x Qb8B Q6O Qb7z Qap QhE Qb8 QBM QcA QFZ Qrj QQ Qly QaA Qar QaR Qaf Qad QY Qac Qbz.


Import Qb8C Qb7y Qoy QbR Qae QZ QBj QaF QbG.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition Ybr(s:state 64 F):=
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s/\
driver_orders bs pl bo msg tx head s.

Lemma Yu4(s t:state 64 F):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ybr s ->Ybr t.
Proof.
intros M D B Keys St Words((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(Yf1k s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
M D B Keys H Low(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yf2B head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Yf1i s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold Yo;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as<-;exact(Low a L).
Qed.

Lemma Yf2Z(s t:state 64 F)parent r:
mapped s ->YF s parent ->YH parent ->
evaluate(YnE,s)=(r,t) ->Ybr s ->Ybr t.
Proof.
intros M Act(Low&High&_)Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yu4 s t M D B(fun k _=>Y67 s t r k(proj1 M)Run)
(Y67 s t r _(proj1 M)Run));[|exact Inv].
intros a Bound;apply(YLr s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in*.
rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.







End Accounting.
End QvS.

Module Qb8D.
Import Qb84 Qb83 Qb82 Qan.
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
Import QZ QN QT QU QQ Qad Qbd QaQ QY Qbb Qas QaW Qa5 Qaq Qcl Qbs Qbt QaA QbG Qoe QlS QB1 Qkk QaI Qfi QgD Qar QOK Qb85 Qb86 Qb87 QoX QbR Qcj Qy6 QmF Qb9 Qa3 Qcp QvS Qee QfP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yf2a {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h/\Yx row=tab/\YaP s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M((Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper) & (Warm0&Fields) &Old)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybe s hp r ->YCB s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya7 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf2D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).

destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yvr s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yvr s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybl s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yx r))by(congruence).
destruct(Yf2F s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd5u s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yly s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcY t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd4v s t hp reg(old++pre)r post Group Unique Dom Byte(YvG s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(Y3H s t bs _ old 80 Dom ltac:(lia)Yf1c);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(Y3H s t tx _ fresh 72 Dom ltac:(lia)Yf1d);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yo in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaB t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(YvG s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YB in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbG(Yag true)_(Ybx _ 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:Yj8 t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(Ysz t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Ysz t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf2E s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+split.
*apply(Yrj s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Lemma YWa off:List.In off[16;32;48;64] ->
exists spec,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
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
End Qb8D.

Module Qb8E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qyw QkU Qkk.
Import SourceSemantics.
Import QN QQ QY Qad.
Local Opaque evaluate Yi.

Import QaR Qb9 Qbt Qcp Qb8D Qjh Qac.
 
Lemma Yf2b {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:
Y7 en bs tx msg fence first owns ->owns b len ->
mapped en ->Yo en hp ->Yx r=tab ->YaP en hp r ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/
(forall c k,YZ r c k ->YU b len c k)) ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
forall a,YB b len a ->memory fin a=memory en a.
Proof.
intros(h&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)
O M P Addr(Ready&_)Hit T K Run a A.
unfold Yo in H,P;rewrite P in H;injection H as<-.
assert(Clear:forall c k,YZ r c k ->YU b len c k).
{ destruct Hit as[(off&Ioff&Slot)|Cl];[|exact Cl].
destruct(YWa off Ioff)as(spec&Tin&Mut&Eq);subst off.
destruct(Ybl en tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R&Apart).
assert(item=r)by(apply(Ya7 en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- apply(YvG en fin r hp rv Ready(proj1 M)T Del).
intros(c&k&HitSeg&W);pose proof(Clear c k HitSeg);unfold YB,YU in*;lia.
- apply(YGT en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L&N&E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(Yfg(fun b' len'=>b'=b/\len'=len)r));[|auto].
intros b' len' c k[-> ->];exact(Clear c k).
Qed.

Import Qth Qayc.
Definition Yf2c {F}(x:state 64 F)tx log b len:=
forall e w en snap count hp r v,
Yl e=Yl x ->Ya e(strlit "snap")snap ->
eval(set_locals(locals e)x)Yea5=Some(ValWord snap) ->
witer QkU.journal_guard journal_body e w ->eval w QkU.journal_guard=Some(ValWord v) ->v<>n2w 0 ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yj w(YgQ log(count-n2w 1)%w)0=Word(Yx r) ->
Yo en hp ->YaP en hp r ->Yau r=32 ->
~(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word(Yx r)) ->
forall c k,YZ r c k ->YU b len c k.

Definition Yf2d {F}(x y:state 64 F)bs tx msg fence first log:=
forall owns,Y7 x bs tx msg fence first owns ->
forall b len,owns b len ->Yf2c x tx log b len ->
forall a,YB b len a ->memory y a=memory x a.

Lemma Yf2e {F}(x y z:state 64 F)bs tx msg fence first log:
Yl z=Yl y ->Yf2d x y bs tx msg fence first log ->
Yf2d x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.

Lemma Yf2f {F}(x y:state 64 F)bs tx msg fence first log:
Yl y=Yl x ->Yf2d x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qb8E.

Module QVM.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 Qb9 QaQ Qfi.

Import QRc QaR QaI Qas Qad.

 
Theorem Yf2g {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->
(forall hp old fresh warm,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->Yav X r) ->
(forall b len,X b len ->88<=w2n b/\24<=len/\forall hp,Yo s hp ->w2n b+len<=w2n hp) ->
Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds)Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L&S&E);exact(conj L(conj S(E h H)))].
Qed.
End QVM.

Module Qb6.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qd5 Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad QVM Qn6 QmS.
Definition Yb6 {F}(x y:state 64 F)bs tx msg fence first:=
forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.

Lemma Ya1 {F}(x y:state 64 F)bs tx msg fence first:
Yl y=Yl x ->Yb6 x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(YiS x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.

Lemma Yid {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first X ->
Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
apply(Yf2g s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(Yhp s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yhp s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yhp s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L&K&E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact E.
Qed.

Import QVx QkU.
Lemma YeL {F}(x y z:state 64 F)bs tx msg fence first:
Yb6 x y bs tx msg fence first ->Yb6 y z bs tx msg fence first ->
Yb6 x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.

Lemma Yf2h {F}(x y:state 64 F)bs tx msg fence first(count:word 64):
Yl y=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->
Yb6 x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(YiS x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.

Lemma YZl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:
Ygl s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yo t stop ->
aligned 3 stop ->w2n h<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yh9 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yb6 s t bs tx msg fence first.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_)P Al Span BG TG D B LK owns R.
refine(Yeya s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(Yhp s h h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yhp s h h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yhp s h h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qb6.

Module QVm.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaA Qb2 QjI Qaib QpK QaH Qag Qaid Qte Qaic Qaih Ql2 QaI Qaii Qaq Qas Qnw Qad Qcp.

Import QY QT QU QQ QgD QaQ Qae.

Open Scope N_scope.

Import QfL QFp Qa5 Ql2 Qb2 QaaH Qnw.
Definition YII(hp:word 64)r key:=let a:=table_arrays_at r in
YoP(Yx r)hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key(Yau r).
Lemma Yf2i hp stop r key:
YII hp r key ->w2n hp<=w2n stop ->YII stop r key.
Proof.
intros(Foot&End&Apart)Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma Yf2j {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
YoP(Yx r)keys(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key(Yau r) ->
w2n keys<=w2n stop ->YaP t stop q ->YII stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yau r<=w2n stop);lia|].
exact(Ybkz t(Yx q)keys nodes order pos(Yau q)(table_stride q)(YcZ(table_arrays_at q))key Lay Foot End).
Qed.
Theorem Yf2k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YII hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\
YII stop target key/\Yx target=Yx r/\
Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(YdcC s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
(fun stop target=>YII stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(Yf2i hp);assumption.
- destruct(YeKh s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns&ord&stop&Next&Al&Grown)];[now left|].
destruct(YoS s t hp ret Map Ptr Align Limit Run)as(_&top&H&_&Span).
unfold Yo in H,Next;rewrite Next in H;injection H as<-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(Yf2j t stop r hp ns ord key Q(proj1 Span)Grown)))).
Qed.
End QVm.

Module QVS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QfZ Qas Qaq Qad QaW Qbb QcF Qbt QaQ Qbd QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QRS Qn6 Qcp QHU Qb4G.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp/\Yx r=dst/\YaP s hp r/\YXs hp r key.
Lemma Yf2l {F}(s:state 64 F)dst key hp r:
undo_key s dst key ->Yo s hp ->Yx r=dst ->Ybe s hp r ->
YaP s hp r/\YXs hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya7 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Import QVm.
Definition Yf2m {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp/\Yx r=dst/\YaP s hp r/\YII hp r key.
Lemma Yf2n {F}(s:state 64 F)dst key hp r:
Yf2m s dst key ->Yo s hp ->Yx r=dst ->Ybe s hp r ->
YaP s hp r/\YII hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya7 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.

Lemma Yf2o {F}(s:state 64 F)dst key:undo_key s dst key ->Yf2m s dst key.
Proof.
intros(hp&r&H&A&R&Q);exists hp,r;exact(conj H(conj A(conj R(YeLP hp r key Q)))).
Qed.
Theorem Yf2p {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
List.In spec tx_rows ->Yf2m s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Tin Supported D ArgD Key Val Run.
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf2n s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YetS s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)
as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YAR t top owns _ _(fun r=>proj1(middle_members front tail(YdA target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhp s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YBU s t ret M Run)as Gl.
exists top,old,(pre++YdA target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdA target arrays::post))++warm=front++YdA target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem Yf2q {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
List.In spec tx_rows ->undo_key s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(Yf2p s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec(Yf2o s dst key K)).
Qed.
End QVS.

Module Qb8F.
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
Import QN QT QU QQ Qad QaQ QY Qbb Qas QaW QaA QaI QgD Qb85 QoX Qb9 Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb6 QVS QiD.
Lemma Yf2r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h/\Yx row=tab/\YaP s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yb6 s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot(hq&row&Hq&Erow&Trunc)Arg Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(Yid s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd0 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybe s hp r ->YCB s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya7 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf2D s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
exact After.
Qed.

Lemma Yf2s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb6 s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(Yid s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd0 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(Yf2q s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qb8F.

Module Qb8G.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qy6.
Theorem Yf2t {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(Ysz s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(Ysz s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:YaB t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFW s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qb8G.

Module Qb8H.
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
Import Qae Qcj Qkj Qaq QaQ Qac QbR QaI Qad Qy4 QRc QV4 Qb9 QlS QGO Qvo QSj QBh Qjz QiC QkX Qbb QaW Qbd Qas QY QaH.

Import Qbj Qy6 QaR Qyk Qb7w Qb5T Qb4V Qar Qbz Qa5 QZ.

Import Qb7x Qb8G QVx Qd5 Qaa QQ.
 
Theorem Yf2u {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybe s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(Yeya s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->Ybe s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(Ysz s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(Ysz s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(Ysz s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->Ybe s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf2t s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YB in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(YqN s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)
as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(Ysz t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Ysz t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qb8H.

Module Qb8I.
Import Qb84 Qb83 Qb82 Qan Qb6.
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
Import QZ QN QT QU QQ Qad QY Qas Qaq QaA QbG QlS Qkk QaI Qar QbR Qy6 QmF Qa3 QvS Qee QfP.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QAZ QsF Qb8H Qxs QkU QtN Qac QlP QIP Qd5.
Theorem Yf2v {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl s=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yf1 prior tab ->w2n msg+176<=w2n tab ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t/\Yb6 s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old)
(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YCA w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo s hp)by(unfold Yo in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YqN w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybe s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
pose proof(YvG s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yo t hp)by(unfold Yo in*;rewrite(QlP.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c&k&Seg&Cin).
pose proof(Yre s hp r c k Rs Seg);unfold YB in Cin;lia. }
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeZ0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YB in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(YZl s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf2u s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm
M Inv Layen Ht Al(conj(N.le_refl _)Lim)_ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a C;apply Early;unfold YB in C;lia|exact Warm0].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply Early;rewrite Yq by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf28 head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply Writes;intros(c&k&Seg&Cin).
pose proof(Apart b len c k(or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold YU,YB in*;lia.
Qed.
End Qb8I.

Module Qb8J.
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
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYN QbC QkZ Q85 QaNj QP4 QaYO QMt QaYX QaYK QaYZ QaNR Q2G QaYE Qq4 QcC Qfj Qaq Qdj QfK QBa.
Definition Yf2w(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma Yf2x {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:
w2n bs<=w2n tab ->YdE s tab keys nodes ord pos size stride cap ->
YvH(Yf2w bs)tab stride keys nodes ord cap.
Proof.
intros Low((N0&O&H) &K&N1&Rest)b n Bound.
unfold Yf2w in Bound;unfold YnB,YU;repeat split;left;lia.
Qed.
End Qb8J.

Module Qb8K.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Q3h Qbj QUT QabZ Qabd Qaba Qoh Qb8J.
Theorem Yf2y {F}(s t:state 64 F)hp r key value ret base bytes cell:
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yx r) ->YB base bytes cell ->
memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Rest).
pose proof Lay as((NF&NO&Bound) &KL&KN&_).
apply(Ykj s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(Yf2x s(Yx r) (Yx r)_ _ _ pos _ _ _(N.le_refl _)Lay base bytes Below).
Qed.
End Qb8K.

Module Qb8L.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qrg.
Open Scope N_scope.

Import combin.
Import Qbu Qbi.
Local Opaque evaluate Yi.
Lemma Yf2z(addr:word 64)dm(Outside:~dm addr)ws:
forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma Yf30 {F}(s t:state 64 F)e e0 r addr:
~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[exact(Yf2z _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma Yf31 {F}(s t:state 64 F)e e0 r addr:
~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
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
Lemma Yf32(x:prog 64*state 64 F):
reached root start(fst x)(snd x) ->Ypk(fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E.
pose proof(YP _ _ Code _ _ Reach)as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YL9 _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(YbD _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve[exact(f_equal(fun m=>m addr) (Yae2 _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m addr) (Yawt _ _ _ _ _ _ _ E))|
exact(Yf30 _ _ _ _ _ _ Outside E)|exact(Yf31 _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (Yae3 _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as<- <-;destruct v;reflexivity].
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
Theorem Yf33 {F}(s t:state 64 F)p r a:
code s=Yi ->~memaddrs s a ->Ypk p=true ->
evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(Yf32 p s a C Out(p,s)(reached_root _ _)Q r t E). Qed.
End Qb8L.

Module Qb8M.
Import Qb84 Qb83 Qb82 Qan Qb6.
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
Import QZ QN QT QU QQ Qad QY Qas Qaq QaA QbG QlS QaI Qar QbR Qy6 QmF Qa3 QvS Qee QfP.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QAZ QsF Qb8H Qxs QkU QtN Qac Qd5 Qyw Qnw Qb8K Qb8L Qbu Qih Qit.
Theorem Yf34 {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl s=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yf1 prior tab ->w2n msg+176<=w2n tab ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t/\Yb6 s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old)
(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YCA w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo s hp)by(unfold Yo in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YqN w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybe s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
destruct(YoS s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(Yf2y s t hp r key value ret(n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(YB5 a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf33 s t _ _ a(proj1 M)Bad(Yaws _ _ _ _ setter_decl)Run). }
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YGT s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeZ0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(Yfg _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(YZl s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf2u s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a C;apply Early;unfold YB in C;lia|exact Warm0].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply Early;rewrite Yq by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf28 head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply(YGT s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:YS bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb&Ln&Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(Yfg _ r)Apart b len(or_introl O))Within)))).
Qed.
End Qb8M.

Module Qb8N.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QCS Q42 Qb2 QdA.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QRS Qn6 Qb2u QoX Qcp.
Definition Yf35 {F}(s:state 64 F)(dst:word 64):=
forall hp row,Yo s hp ->Yx row=dst ->
Ybe s hp row ->YCB s row.

Theorem Yf36 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
Yys s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->Yf35 s dst ->
Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(h&parts&records&zones&os&fs&index&H&_&_&CatalogT&_&Strong&_)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:YaP s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence)Rt))).
assert(Q:forall x,Ycy key(Yau target)x ->exists b len,YmT owns(front++tail)b len/\YB b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeoJ s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhp s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YBU s t ret M Run)as Gl.
exists top,old,(pre++YdA target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdA target arrays::post))++warm=front++YdA target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qb8N.

Module Qb8O.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QZa QeH Qb3g Qty Qb3H QiC Qb8N Qb4F Qcp QaxV.
Lemma Yf37 {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(YaR s tx)tx_rows fs ->List.NoDup(map Yx fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->List.In i[8;24;40;56] ->Yj s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows/\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];
first[exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer&InP&Eq).
destruct(List.In_nth_error _ _ Member)as(j&J);destruct(List.In_nth_error _ _ InP)as(k&K).
destruct(YDw _ _ _ j spec Bind J)as(u&U& (_&Su) &_).
destruct(YDw _ _ _ k peer Bind K)as(v&V& (_&Sv) &_).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as<-;apply Mut;now rewrite Eq.
Qed.
Theorem Yf38(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf35 s dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycy key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp/\Yx row=dst/\YaP t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yys s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YZQ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yeb2;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf36 s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds)
(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaP s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Ycy key(Yau item)x ->exists b len,YmT extended peers b len/\YB b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(YetR s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yx item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre item post arrays);rewrite<-FreshEq.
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
- apply(Yf37 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yx item))in Same;congruence.
+unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:Ycw parts records zones packet(w2n stop-w2n packet) ->
Ycw more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yer3 s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YB in*;lia].
Qed.
End Qb8O.

Module Qb8P.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QfZ Qas Qa5 Qaq Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd QY QQ QU QT.
Open Scope N_scope.
Import QkI QYV QbR Qcj.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaI QaA Qb9 Qcj QbG Qn6 Qem QRS.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa3 QVS Qb8O Qb7x QmQ QHU Qb4G.
Theorem Yf39 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf2m s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf2p s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len \/YZ st b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf2n s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YetT s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbG(Yag true)_(Ybx _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows freshNew).
{ apply(YTY t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yhp t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yhp t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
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
- apply(Yf37 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yx item))in Same;congruence.
+unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeFW s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YBU s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem Yf3A {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(Yf39 s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut(Yf2o s dst key K)).
Qed.
End Qb8P.

Module Qb8Q.
Import Qb84 Qb83 Qb82 Qan.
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
Import QZ QN QT QU QQ QaQ QY QaW Qaq Qcl Qbs QaA QbG Qar Qy6 QmF QvS Qee QfP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QVS Qb8P.
Theorem Yf3B {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
Yf2m s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf39 s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yrj s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Theorem Yf3C {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(Yf3B head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot(Yf2o s tab key K)).
Qed.
End Qb8Q.

Module Qb8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaQ Qad QaH Qaq QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qaq.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qaz Qas Qbt Qcp QaA.

Import Qr2 QjI Qb9 QeP Qbd Qbb QeI Qd5 Qaq Qly.
Definition YJR {F}(s:state 64 F)bs tx msg:=
YfO s tx(YE bs) /\YbW s bs tx/\YjK s msg 152/\YjK s msg 160.
Definition Yf3D {F}(s:state 64 F)tx(old warm:list table_instance)r:=
List.In r old \/List.In r warm \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r).
Definition Yf3E {F}(s:state 64 F)bs tx msg old fresh warm a:=
YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\Yf3D s tx old warm r/\YZ r b len/\YB b len a.

Lemma Yf3F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;24;40;56]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->
YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yf3E s bs tx msg old fresh warm a ->memory t a=memory s a) ->
Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybl s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Yqr t hp stop q Grow);apply(Yep s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+left;rewrite ListEq;apply in_elt.
+right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem Yf3G {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfO s tx(YE bs) ->YbW s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Yf3E s bs tx msg old fresh warm a ->memory t a=memory s a) ->
YfO t tx(YE bs) /\YbW t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf3F s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto)ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yf3F s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yf3F s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma Yf3H {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off[152;160] ->YjK s msg off ->
(forall a,Yf3E s bs tx msg old fresh warm a ->memory t a=memory s a) ->YjK t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H&_&_&_&_&_&MF&FH&_&_&_&_&W&Gr&_).
apply(Yedr s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows/\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd YaF message_access_rows)|exists(List.hd YaF(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec&In&E).
destruct(Ybl s msg _ _ spec W In)as(pre&q&post&Eq& (_&Sq) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(Ya7 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem Yf3I {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->YJR s bs tx msg ->
(forall a,Yf3E s bs tx msg old fresh warm a ->memory t a=memory s a) ->YJR t bs tx msg.
Proof.
intros Lay P Grow D B(Cache&Idx&Aa&Ak)K.
destruct(Yf3G s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C&I).
split;[exact C|split;[exact I|split]].
- exact(Yf3H s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B(or_introl eq_refl)Aa K).
- exact(Yf3H s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B(or_intror(or_introl eq_refl))Ak K).
Qed.
End Qb8R.

Module Qb8S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qbt QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI QaA.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb8O Qb8R Qb8D QAZ Qd5 QtN Qbj.
Import SourceSemantics.
Import QN QY.
Local Opaque evaluate Yi.
Definition Yf3J {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
YS bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\Yf3D s tx old warm q/\YZ q b len.

Lemma Yf3K {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yue s bs pl rows n bo arr tx log builder msg fence first inners ->
(forall p,Yf1 prior p ->exists q,List.In q inners/\Yx q=p) ->
((exists off,List.In off[16;32;48;64] /\Yj s tx off=Word tab) \/Yf1 prior tab) ->
exists r,Yx r=tab/\Ybe s hp r/\
Yav(Yf3J s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv[(off&Ioff&Slot)|Rg].
- destruct(YWa off Ioff)as(spec&Tin&Mut&Eq);subst off.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&ND&_).
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q&J&Peer&Seg)]Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->Yx item<>Yx q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2(map Yx(old++pre))(map Yx(post++warm))(Yx item)ND).
rewrite<-map_app,E;apply in_map;rewrite<-app_assoc;exact In. }
destruct Peer as[O|[W|(i&Off&Same)]].
+apply Ne;apply in_or_app;now left.
+apply Ne;repeat(apply in_or_app;right);exact W.
+intros SameAddr;apply(Yf37 s tx fresh spec(Yx item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r&I&Addr).
destruct(YCA s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R&A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q&J&_&Seg)]Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.

Lemma Yf3L {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf3E s bs tx msg old fresh warm a ->
exists b len,Yf3J s bs pl rows n bo arr tx log builder fence first old fresh warm b len/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YB b len a.
Proof.
intros Lay D;pose proof Lay as(_&_&_&_&_&FM&MF&_&_&_&_&_&_&Gr&_&Bounds).
destruct D as[B|[T|[M|(q&b&len&J&Peer&Seg&C)]]].
- assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L&K&U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold YB in*;lia.
- pose proof(proj1(proj1 Gr q J))as(L&W&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qb8S.

Module Qb8T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QZ QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb8R Qxs QtN Qyw QlS QkU QlP Qkk Qnw.
Import SourceSemantics.
Import QN QQ QY QZ Qad.
Local Opaque evaluate Yi.
Import Qac Qb8S Qr2 QeI Qb8C.
Lemma Yf3M {F}(s t:state 64 F)bs tx msg:
Yl t=Yl s ->YJR s bs tx msg ->YJR t bs tx msg.
Proof.
intros Fr(C&I&A&K).
split;[exact(Yw8 s t _ _ C(f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(YdM s t bs tx Fr I)(conj(Yf2X s t msg 152 Fr A)(Yf2X s t msg 160 Fr K))).
Qed.

Theorem Yf3N {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->YJR w bs tx msg ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/Yf1 prior tab) ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
YJR fin bs tx msg/\(forall i,i=152 \/i=160 ->Yj fin msg i=Yj w msg i).
Proof.
intros(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame M Reads Tr T K Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo en hp)by(unfold Yo in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yj in Tr;rewrite Mem in Tr.
destruct(Yf3K w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r&Addr&Ready&Apart).
assert(Rs:Ybe en hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T.
assert(Keep:forall a,Yf3E w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite<-Mem.
destruct(Yf3L w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b&len&R&Low&Sz&End&C).
destruct Run as[Del|(value&V&SetRun)].
- apply(YvG en fin r hp rv Rs(proj1 M)T Del).
intros(c&k&Hit&Cont);pose proof(Apart b len c k R Hit);unfold YU,YB in*;lia.
- apply(YGT en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(Yfg _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value&V&SetRun)].
+destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
assert(P:Yo fin hp)by(unfold Yo;rewrite(QlP.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(Yf3I w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
+destruct(evaluate_invariants _ _ _ _ SetRun)as(D&_&B&_).
destruct(YoS en fin hp rv M Hen Al Lim SetRun)as(_&top&P&_&Span).
exact(Yf3I w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
- intros i J;unfold Yj;apply Keep;right;right;left;unfold YB;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qb8T.

Module Qqp.
Import Qb84 Qb83 Qb82 Qan Qb4H Qb8E QaS Qib QlP Qb6 Qb8F QaR.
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
Import QN QQ QvS Qar QT Qb7x Q6O Qoy QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QY QU Qac Qxs Qb4D QSD Qth QaC QDy Qb4C QaA QpV QJO Qds Qjh QJ QkU Qd1 Qcp QHU QGp Qas Qad QtN Qb8D Qb8I Qb8M Qb8Q Qae QzR QiH Qkk QlP Qaq QaR Qa3.
Definition Yj4 {F}(x y:state 64 F):=
(forall a,w2n Yz<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x/\
(forall low,YaJ low(globals x) ->YaJ low(globals y)).

Lemma Ymx {F}(s t:state 64 F):Yl t=Yl s ->Yj4 s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma Yoy {F}(s t u:state 64 F):Yj4 s t ->Yj4 t u ->Yj4 s u.
Proof.
intros(A&B&Dom&Mono)(C&D&Dom2&Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import Qb8R Qb8T.
Definition YqM {F}(x y:state 64 F)bs tx msg:=
YJR x bs tx msg ->YJR y bs tx msg/\
(forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i).
Lemma YyQ {F}(x y:state 64 F)bs tx msg:
Yl y=Yl x ->YqM x y bs tx msg.
Proof.
intros Same R;split;[exact(Yf3M x y bs tx msg Same R)|].
intros i _;unfold Yj;now rewrite(f_equal(@memory _ _)Same:memory y=memory x).
Qed.
Lemma YzC {F}(x y z:state 64 F)bs tx msg:
YqM x y bs tx msg ->YqM y z bs tx msg ->YqM x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry&K);destruct(B Ry)as(Rz&L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg1 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma Ycn(s t:state 64 F):Yl t=Yl s ->G s ->G t.
Proof.
intros Same(Pair&Order);split.
- eapply Yf1j;[exact Same|exact Pair].
- exact(Yf2A bs pl bo msg tx head s t(f_equal(@memory _ _)Same)Order).
Qed.


Definition Yf3O(en:state 64 F)prior(tab key:word 64):Prop:=
exists hp r,Yo en hp/\Yx r=tab/\YaP en hp r/\YXs hp r key/\
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/
(Yf1 prior tab/\Yau r=32/\w2n packet+96<=w2n tab)).

Lemma Yf3P(w en:state 64 F)count prior tab key:
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YQP(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->
w2n(count-n2w 1)%w<w2n count ->
Yj w(YgQ log(count-n2w 1)%w)0=Word tab ->
Yj w(YgQ log(count-n2w 1)%w)8=Word key ->
Yv6 w tx address prior tab key ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yf3O en prior tab key.
Proof.
intros(n0&L&N&_& (hp&outer&members&Reg&_&Id&Dir&_&Keys&Inner) &_&_&OH&_)
Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as<-.
destruct Dir as(_&Slot&_&_&H&_&_&_& (Ro&_&Rows&_) &_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)Frame).
assert(Be:be en=be w)by exact(f_equal(@be _ _)Frame).
assert(Hp:Yo en hp).
{ unfold Yo;rewrite(f_equal(@globals _ _)Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,YkS w log(w2n count)hp r ->Yx r=tab ->YXs hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k&K&Gk);rewrite Key in K;injection K as<-;exact Gk. }
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r&Sr&Tr&_&Hist).
assert(Er:Yx r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(YhG w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold Yj;rewrite Mem;exact Sl].
- assert(Er:Yx outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(YhG w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold Yj;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r&Ir&Er&Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(YhG w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.

 
Theorem Y80(x ep:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(Qd1.epilogue_call,x)=(None,ep) ->(G ep/\Yb6 x ep bs tx msg fence first) /\Yj4 x ep/\YqM x ep bs tx msg/\Yf2d x ep bs tx msg fence first log/\YIr x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(Y9k x ep(proj1 M)Run)as[Fr|(e&last&sw&Fe&Snap&ArgSnap&W&Stop&Fl)].
- exact(conj(conj(Ycn x ep Fr Gx)(Ya1 x ep bs tx msg fence first Fr))(conj(Ymx x ep Fr)(conj(YyQ x ep bs tx msg Fr)(conj(Yf2f x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last/\Yb6 x last bs tx msg fence first) /\Yj4 x last/\YqM x last bs tx msg/\Yf2d x last bs tx msg fence first log/\YIr x last log).
{ destruct End as((Gt&Pres) &Prot&R&Words&Pass).
exact(conj(conj(Ycn last ep Fl Gt)(YeL x last ep bs tx msg fence first Pres(Ya1 last ep bs tx msg fence first Fl)))(conj(Yoy x last ep Prot(Ymx last ep Fl))
(conj(YzC x last ep bs tx msg R(YyQ last ep bs tx msg Fl))(conj(Yf2e x last ep bs tx msg fence first log Fl Words)(Yeta x last ep log Fl Pass))))). }
pose proof(Ycn x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(YxP bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)
as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\(G last/\Yb6 x last bs tx msg fence first) /\Yj4 x last/\YqM x last bs tx msg/\Yf2d x last bs tx msg fence first log/\YIr x last log)by exact(proj2 Post).
pose proof(Ymx x e Fe)as Pe.
pose proof(YyQ x e bs tx msg Fe)as Re.
pose proof(Ya1 x e bs tx msg fence first Fe)as PeR.
pose proof(Yf2f x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw& (Gw&Pres) &Pw&Rw&KeepW&PassW).
pose proof(YetO e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YQ _ _ _ _ B Mw)|].
destruct(YapJ w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeLZ(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Ycn;[exact FrEn|].
eapply Yu4;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yiy,YlS in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yf3P w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(Yeta x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW&Keep).
destruct Target as(h&rr&Hh&Addr&Row&Zone&_).
pose proof(proj1(proj1 Gx))as(h0&os&fs&ws&P0&_&Lim0&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw&Hw&Lhw&_).
assert(Hen:Yo en hw).
{ unfold Yo;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yo in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1&os1&fs1&ws1&P1&_&_&_&TxEnd&FM&MF&FH&_).
assert(h1=h)by(unfold Yo in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(YetZ w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right];
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]))
as(GrF&Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(Yf2e x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(Yf2h w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite<-(KeepW owns Rx b len Ob Clear a A).
rewrite<-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h&rr&Hh&Addr&Row&Zone&Which).
refine(Yf2b en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered&Width&High)];[now left|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr)Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(YzC x fin u bs tx msg _(YyQ fin u bs tx msg FrU)).
apply(YzC x w fin bs tx msg Rw);intro R.
refine(Yf3N w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(Yoy x fin u _(Ymx fin u FrU)).
apply(Yoy x en fin).
- apply(Yoy x w en Pw).
refine(Yoy w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ymx _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&P&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h&rr&Hh&Addr&Row&_).
pose proof(proj1(proj1 Gen))as(h0&os&fs&ws&P0&_&Lim&_).
assert(h=h0)by(unfold Yo in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&P&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YGk low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(YvG en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(YiI en h rr c len Row Seg);unfold YB in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YK2 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin/\Yb6 en fin bs tx msg fence first).
{ split;[exact(Ycn fin u FrU(proj1 End))|].
apply(YeL x w u bs tx msg fence first Pres).
apply(YeL w en u bs tx msg fence first(Yf2h w en bs tx msg fence first count FrEn)).
exact(YeL en fin u bs tx msg fence first(proj2 End)(Ya1 fin u bs tx msg fence first FrU)). }
pose proof(Yp3 en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At&Eval)|(At&Eval&Value)].
+destruct Target as(h&r0&Hp&Addr&Row&_& [(off&Ioff&Slot)|(Reg&Width&High)]).
*destruct(YWa off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf2a head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(Yf2r en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
*exact(Yf2v head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
pose proof Target as(h&r0&Hp&Addr&Row&Zone& [TxSlot|(Reg&Width&High)]).
*destruct TxSlot as(off&Ioff&Slot).
destruct(YWa off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf3C head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Yf2s en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
*exact(Yf34 head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End Qqp.

Module Qb8U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QT QU QZ QoX QQ Qb9 Qkk QlP QaI QaR QN Qaq Qas QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yf3Q {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop)row tab ret:
Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)
BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:YcY s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Fields row Member)as(hr&item&Hi&Si&Live).
unfold Yo in Hi;rewrite H in Hi;injection Hi as<-.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(Ybl s tx _ _ row Tx Member)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 Live)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(YvG s t item hp ret(proj1 Live)(proj1 M)Arg Run)as Keep.
assert(W:forall b len x,extra b len ->YB b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold YU in D;unfold YB in*;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I(proj1 M)Run)as Gl.
assert(P:Yo t hp)by(unfold Yo;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaP s hp r ->
exists q,Yx q=Yx r/\Yau q=Yau r/\YaP t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(Yx r=Yx item))as[Eq|Ne].
- assert(E:r=item)by(exact(Ya7 s hp hp r item(proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(Yd5u s t hp item ret(proj1 Live)(proj2 Live)(proj1 M)Arg Run)as(Deleted&New).
destruct(proj1 Live)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(Yep s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2 Group item r InItem I(not_eq_sym Ne)b len addr size Seg Target)as D.
unfold YU in D;unfold YB in*;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya7 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya7 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yx q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yj in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb8U.

Module QOt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.
Import Q3O QVz Qa9d QFZ Qa9U Qyg Qwg Qa9e Q8V QdU Qaw QaZ Qay Qpe.
Definition YDy:=match YcQq with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
End QOt.

Module Qb8V.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QjB QBF QOt QaMi.
Theorem Yf3R {F}:@YDu F YDy.
Proof. apply(YcO4 _(@YcO5 F 24));vm_compute;reflexivity. Qed.
End Qb8V.

Module QN5.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QjB QBF.
Lemma Yf3S {F} f args key h:
@YDu F h ->@YDu F(panLang.Call(Some(None,Some(strlit "EvmErr",(key,h))))f args).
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
Definition Yf3T:=match YbO2 with
|Dec _ _ _(panLang.Call(Some(_,Some(_,(_,h))))_ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:YbO2=Dec(strlit "err")One(Const(n2w 0))
(panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yf3T))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)Yf3T=true/\
evm_error_free(evm_safe_callee 16)YYX=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf3U {F}:@YDu F Ycr.
Proof.
destruct failed_prefix_shape as(Outer&Snap&Cond);rewrite Outer;apply YbNe.
- rewrite Snap;apply YbNd;rewrite Cond;apply YbNe.
+rewrite create_handler_shape;apply YbNd,Yf3S.
exact(YAd _(@Ym7 F 16)_(proj1 create_handler_safe)).
+exact(YAd _(@Ym7 F 16)_(proj2 create_handler_safe)).
- exact(YAd _(@Ym7 F 16)panLang.Skip eq_refl).
Qed.
End QN5.

Module Qmc.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Definition delete_family:=Ydr(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yap k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz QaxW QaR Qw2 QDy QtN QaxV QzD QaQ QkB QED QCF QHy Qawe.
Lemma YxN {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:
Y7 s bs tx msg fence first owns ->Yo s hp ->
YeT s floor child a b ->
Yaa(memory s)child 168=Yaa(memory s)msg 152 ->Yaa(memory s)child 176=Yaa(memory s)msg 160 ->
YeT s hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Ac St.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold Yaa in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yx a=Yx ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yx b=Yx ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(Ya7 s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya7 s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

destruct C as(P1&P2&W1&W2&L1&L2&Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _(conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.


Import QHZ Qb08 QkU QaC QaxO Qax2 QzD.
End Qmc.

Module Q7R.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qap QZ Qmc Qbj Qu1 QaR QhE QkB Qbz Qad Qae.
Open Scope N_scope.
Definition Yf3V {F}(s:state 64 F)child:Prop:=exists bs tx msg fence first owns,
Y7 s bs tx msg fence first owns/\Yaa(memory s)child 168=Yaa(memory s)msg 152/\Yaa(memory s)child 176=Yaa(memory s)msg 160.
End Q7R.

Module Qb8W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QAR Qd1 Qdh Qb4 QkB Qeu QfF QdT Qnm Qah Qce QN5 QBF QjB QRn Qbh Qbi.
Import QbU QQu Qbu ProtectedGlobal Qa3 Qak.
Import Qad QOt Qyg Qbo Qay QZ Qae QhE QYU Qo0 Qbc QDO QaH QJ QaK.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
Import Qbp Q7R QdI.

Import QcX Qky.
Definition Yf3W {F}(s en:state 64 F)(hp:word 64):=exists msg key,
Ya s(strlit "msg")msg/\Ya en(strlit "addr")key/\
(w2n(msg+n2w 32)%w+8<=w2n hp ->Yj s msg 32=Word key).

Theorem Yf3X {F}(s t:state 64 F)hp n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "n")n ->w2n n<=65536 ->
evaluate(YDy,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YDy s(Yh guestFn_set_code)en/\
Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.Yl t=Qac.Yl fin/\Yf3W s en hp/\
(forall addr,w2n Yz<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&AlAt&Al&At&Tail& ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdT st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yz).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(Ydq q _ _ _ _(Ymh q eq_refl)Tail)as(u&Copy&Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(Ydq q _ _ _ _(Ymh q eq_refl)Next)as(v&SetCall&End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(Yc1 c u None _ _ Copy)as(bd&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(CodeAt:code c=Yi)by exact(YP _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YW9 st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct(Yc1 u v None _ _ SetCall)as(bd&env&sh&value&fin&Ent&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg0 u _ _ Read)as(key& ->).
destruct(YIq u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YNx st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yz)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yab hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(Ypb _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj _(conj _(conj Body(conj Last(conj _ _)))))))))).
- eapply(Yd4r s u);[reflexivity|exact Heap].
- change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals u)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+intro Bound;unfold Yj in*;rewrite<-Cell;symmetry;apply OutsideCopy;auto.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.

Theorem Yf3Y {F}(s t:state 64 F)hp n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "n")n ->w2n n<=65536 ->
evaluate(YDy,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YDy s(Yh guestFn_set_code)en/\
Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.Yl t=Qac.Yl fin/\Yf3W s en hp.
Proof.
intros M HP Max Narg Small Run.
destruct(Yf3X s t hp n ret M HP Max Narg Small Run)
as(en&fin&v&At&Code&Len&Range&Heap&A&I&E&Last&Addr&_).
exists en,fin,v;auto 12.
Qed.
End Qb8W.

Module QvV.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QjI QZ Qb9 Qbj QaR Qaq Qas QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yf3Z {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
rewrite BG,Bs in B;injection B as<-;rewrite TG,Ts in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->
Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->
YaP t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item I)as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya7 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(Yqr t hp stop r Grow);apply(Yep s t hp r Tr Dom Byte).
intros x len a Seg[Low End];destruct Ready as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide x len Seg)as(Lo&_&Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold YU in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(YhD s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists stop,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Write;[exact Val| | |]];
rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+exact(conj(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.

Theorem YMA {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(Yf3Z s t bs tx msg fence first hp stop owns packet bytes low
Group H T Grow Room Guard B G Dom Byte(N.le_trans _ _ _ Low(N.le_add_r _ _))).
Qed.

Theorem Yf3a {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(YMA s t bs tx msg fence first hp stop owns packet bytes 0
Group H T Grow(or_introl Room)Guard B G Dom Byte(N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.

Theorem Yf3b {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_&_&_&_&_&_&_&_&_&Low&_).
exact(Yf3a s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End QvV.

Module QCo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QT QU Qb8V Qbq QQ QOt Qb8W QJ QvV QcJ QiI QaR Qad Qbp QnA Qct Qae.
Open Scope N_scope.

Lemma Yty {F}(s t:state 64 F)bs tx msg fence first owns h top:
Y7 s bs tx msg fence first owns ->table_heap_frame s t h top ->
Yaw s ->Yaw t.
Proof.
intros Group[H T A S B G Dom Byte Keep].
pose proof Group as(h0&os&fs&ws&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(Yf3b s t bs tx msg fence first h top owns h 0 Group H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)).
Qed.

Theorem Yf3c {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:
let reg:=fun st=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached YDy s(Yh guestFn_set_code)en ->
Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->
w2n hp+w2n n<=w2n Yz ->Yo s hp ->Yf3W s en hp ->reg en ->
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
Yaw en ->reg fin/\Yaw fin/\forall a,watch a ->memory fin a=memory en a) ->
evaluate(YDy,s)=(r,t) ->YaW r ->reg s ->Yaw s ->
reg t/\Yaw t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf3R s t err(proj1 M)Run). }
2:{ exfalso;refine(YdP0 _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf3Y s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(YgG s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec(Yty s en bs tx msg fence first owns _ _(proj1 Init)Heap Links))as(Rt&L&W).
split;[exact(Yf9 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(Yce fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QCo.

Module Qb8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QjI QZ Qbb Qb9 QaI QaR QN Qaq Qas QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition Yf3d {F}(s t:state 64 F)bs tx(extra:word 64->N->Prop):=
forall hp old fresh,Yo s hp ->
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->
YcY s hp extra(old++fresh) ->
exists stop,Yo t stop/\w2n hp<=w2n stop/\
forall b len x,YmT extra(old++fresh)b len ->YB b len x ->memory t x=memory s x.

Theorem Yf3e {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop):
Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->
Y7 t bs tx msg fence first extra ->
memaddrs t=memaddrs s ->be t=be s ->Yf3d s t bs tx extra ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)
BlockOwn TxOwn Links
(h2&o2&f2&w2&_&_&_&_&_&_&_&_&Bt&Tt&_)Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:YcY s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Frame hp old fresh H Block Tx Group)as(stop&P&Span&Keep).
assert(W:forall b len x,extra b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

assert(Next:forall r,List.In r(old++fresh) ->YaP s hp r ->
exists q,Yx q=Yx r/\Yau q=Yau r/\YaP t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(Yqr t hp stop r Span);apply(Yep s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya7 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya7 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yx q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yj in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb8X.

Module Qb8Y.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QT QU QAZ QQ Qb8X QOK Qkk Qoh Qio QlP QaI QmS QaR QN Qaq Qas Qib Qad Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).

Local Lemma Yf3f {F}(s:state 64 F)hp r c k:
Ybe s hp r ->YZ r c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YPB s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YZ,YJQ,YtE in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ,Qas.table_stride in*;nia.
Qed.

Definition Yf3g {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(body:prog 64):=
exists items r,Yue s bs pl rows n bo arr tx log builder msg fence first items/\
List.In r items/\Ya s(strlit "t")(Yx r) /\
(body=insert ->exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value).

Theorem Yf3h {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:
let extra:=YS bs pl rows n bo arr tx log builder fence first in
Y7 s bs tx msg fence first extra ->mapped s ->
(body=insert \/body=del) ->Yf3g s bs pl rows n bo arr tx log builder msg fence first body ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->Yf3d s t bs tx extra.
Proof.
intros extra(h&os&fs&ws&Lay)M Kind(items&r&Ext&InR&T&Args)Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&Bo&To&_&Group&_&Range).
unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Yvr s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yvr s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(YCA s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready&Sep).
assert(Apart:Yav(YmT extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q&Q&I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key&value&K&V).
destruct(YGk(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)
as(stop&P&Span&Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct O as[Own|(q&Q&Seg)];[exact(Range b len Own)|].
exact(Yf3f s hp q b len(proj1(proj1 Rows q Q))Seg). }
destruct Fit as(Low&Width&Bound).
exact(Ykj s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound
(proj1(Yfg _ r)Apart b len O)C).
- exists hp;split.
+unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto) (proj1 M)Run);exact Hp.
+split;[lia|]. intros b len x O C;apply(YvG s t r hp ret Ready(proj1 M)T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold YU in D;unfold YB in*;lia.
Qed.
End Qb8Y.

Module Qb8Z.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdf QAy Qje QkI Qhv QT Qah QU QdV QA2 QHI QpK QQ Qadh Qte QFp QVm Qb4E QlS Qoh QIw Qaij Qbj QaI Qaq Qas Qnw Qad Qa5 Qcp Qae.
Open Scope N_scope.
Import finite_map.
Import panLang.


 
Definition YX2 hp r key:Prop:=
(w2n Yz<=w2n key/\w2n key+Yau r<=dimword 64) \/YII hp r key.

Lemma Yf3i {F}phase(s:state 64 F)hp r key:
YaP s hp r ->aligned 3 hp ->YdcD phase s hp r key ->YX2 hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:Y69 hp r key ->YII hp r key).
{ intro R;pose proof Row as((_&_&_&_&_&_&_&End&pos&_&_&_&Lay&_) &_).
exact(proj2(YdCn s(Yx r)hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_&Res)];[exact(Rel R)|exact Res].
Qed.

Theorem read_result {F}(s t:state 64 F)hp r key value ret:
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YX2 hp r key ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros R H A B[(Hi&Fit)|Res]M T K V Run.
- exact(YdG9 s t hp r key(Word value)ret R H A B Hi Fit M T K V Run).
- exact(YeKh s t hp r key value ret R H A B Res M T K V Run).
Qed.

Theorem Yf3j {F}(s t:state 64 F)hp owns r rows key value ret:
YaP s hp r ->YcY s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
YX2 hp r key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdA r new=r \/w2n hp<=w2n(array_keys new)) /\YaP t stop(YdA r new) /\YcY t stop owns(YdA r new::rows) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yav(YmT owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,YmT owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcA _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Ykj s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End
(proj1(Yfg _ _)Full b n O)C). }
destruct(YoS s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (YdA r a=r \/w2n hp<=w2n(array_keys a)) /\
YaP t stop(YdA r a) /\Yav(YmT owns rows)(YdA r a)).
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(YqI _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeZA t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=YdA r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Yly s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YDt;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.

Local Abbreviation body:=(Yh guestFn_htab_set).
 
Theorem Yf3k {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YX2 hp dst key ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaP s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdA dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaP t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yeo s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcY s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YBW s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Ync s hp directory segments records zones Dir b len Piece)]. }
destruct(Yf3j s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=Yv2 segments hp top).
assert(Shape:more=segments \/(more=Ypf segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,Yv2;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ypj s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+exact(Yap _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(YetQ s t hp top directory segments records zones dst(YdA dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb8Z.

Module Qb8a.
Import Qb84 Qb83 Qb82 Qan.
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
Import QaA QvS Qb8Z Qb7x Qbd QRS QbR Qar QkI Qem QmQ QYV QcF QY QT Qa3 QU QbG QZ Qcl QQ QmF QwK Qbb Qbs Qb9 Qb8O Qn6 QaI QaR QN Qaq Qas QfZ Qy6 QaQ QfP Qad Qa5 Qee Qbt QaW Qcp Qcj.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque Yi evaluate.

 
Definition Y7X {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp/\Yx r=dst/\YaP s hp r/\YX2 hp r key.
Lemma Yf3l {F}(s:state 64 F)dst key hp r:
Y7X s dst key ->Yo s hp ->Yx r=dst ->Ybe s hp r ->
YaP s hp r/\YX2 hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya7 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.

Theorem Yf3m {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
List.In spec tx_rows ->Y7X s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Tin Supported D ArgD Key Val Run.
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf3l s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yf3j s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)
as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YAR t top owns _ _(fun r=>proj1(middle_members front tail(YdA target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhp s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YBU s t ret M Run)as Gl.
exists top,old,(pre++YdA target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YTY t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++YdA target arrays::post))++warm=front++YdA target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem Yf3n {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Y7X s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf3m s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len \/YZ st b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf3l s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yf3k s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbG(Yag true)_(Ybx _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows freshNew).
{ apply(YTY t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yhp t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yhp t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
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
- apply(Yf37 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yx item))in Same;congruence.
+unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeFW s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YBU s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem Yf3o {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
Y7X s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf3n s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yrj s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qb8a.

Module Qb8b.
Import Qb8Z.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qb2 QT QU Qb4G Qb2t QQ QwK QVm QaI Qaq Qas QfZ Qad Qa5 Qcp Qae.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yf3p {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yx(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(YX2 hp dst key \/((forall x,Ycy key(Yau dst)x ->exists b len,YmT owns(pre++post)b len/\YB b len x) /\
w2n key+Yau dst<=dimword 64)) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaP s hp dst ->
YcY s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
(YdA dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaP t top(YdA dst arrays) /\YcY t top owns(pre++YdA dst arrays::post) /\
forall b len x,YmT owns(pre++post)b len ->YB b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yx dst<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct Query as[Resident|(Query&Fit)];
[pose proof(Yf3j s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step
|pose proof(YeoI s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];
destruct Step as(top&arrays&P&A&Span&Origin&New&Rows&Frame);
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));
exact(YAR t top owns _ _(fun r=>proj1(middle_members pre post(YdA dst arrays)r))Rows).
Qed.
End Qb8b.

Module Qb8c.
Import Qb8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb2 Qbd QY QjI QT QU QZ Qb2u QQ Qbb Qb9 QaI QaR QN Qaq Qas QaQ Qad Qee Qbt QaW QeP Qcp Qct Qgm Qb8b QVS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Yf3q {F}(s:state 64 F)tab key:
Yf2m s tab key ->Y7X s tab key.
Proof.
intros(h&r&H&A&R&Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.

Theorem Yf3r {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:
Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(Y7X s tab key \/ (w2n key+record_key_size row<=dimword 64/\
(forall a,Ycy key(record_key_size row)a ->exists b len,extra b len/\YB b len a))) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)
BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yx(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:YcY s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya7 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya7 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yf3p s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(destruct KeyInput as[Res|(Fit&Query)];
[left;exact(proj2(Yf3l s tab key hp item Res H ltac:(congruence) (proj1 Live)))
|right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]])
H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczl s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaP s hp r ->
exists q,Yx q=Yx r/\Yau q=Yau r/\YaP t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(YdA item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(Yqr t hp stop r ltac:(lia));apply(Yep s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya7 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya7 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yx q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yj in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem Yf3s {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:
Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yaw s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yaw t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(Yf3r s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V(or_intror(conj Fit Query))Run).
Qed.
End Qb8c.

Module Qb8d.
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
Import Qb6 QbR QT Qa3 QU QAZ QsF Qd5 QQ Qkk QlP QaI QN Qaq Qyw Qas Qnw Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Theorem Yf3t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/
exists value,Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->
Yb6 s t bs tx msg fence first.
Proof.
intros M(hp&old&fresh&warm&Layen)Ext Ir T K Run0.
destruct(YCA s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)
as(Rs&Apart).
pose proof Layen as(Hen&Al&Lim&_).
destruct Run0 as[Run|(value&V&Run)].
- pose proof(YvG s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yo t hp)by(unfold Yo in*;rewrite(QlP.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeZ0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YB in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YZl s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto.
- destruct(YoS s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(LK:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YGT s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeZ0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(Yfg _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YZl s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End Qb8d.

Module Qb8e.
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
Import QaA Qgd Qb4H Qqp Qb8D QVS Qar QY QU QAZ Qxs Qth QkU Qd5 QQ Qb4C Qac Qb8U QCo Qb8X Qb8Y Qb8c QJO QaR QN Qas Qad Qct QT QzR QiH Qkk QlP Qaq Qa3 Qib Qb6 Qb8F Qb8d QaC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem Yf3u {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->Yaw w ->
Yrl w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->(Yaw u/\Yj4 w u) /\
Yb6 w u bs tx msg fence first/\YIr w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(YapJ w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeLZ(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgQ log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YQP(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YCA w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yx q));unfold sourceBase in Low;lia. }
pose proof(Yf3P w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Old:Y7 w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:Y7 en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(YqN w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws
Lay P Al(conj(N.le_refl _)Lim)Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:Yue en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yo in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(YqN en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(YetW w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:Yaw en).
{ refine(Yty w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
destruct Target as(h0&rr&Hh&Addr&Row&Zone&Which).
assert(h0=h)by(unfold Yo in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(YeL w en u _ _ _ _ _(Yf2h w en _ _ _ _ _ count FrEn)
(YeL en fin u _ _ _ _ _ _(Ya1 fin u _ _ _ _ _ FrU))).
destruct Which as[(off&Ioff&Slot)|(Reg&_)].
+destruct(YWa off Ioff)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
destruct Update as[Del|(v&V&SetRun)].
*exact(Yf2r en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row))))T Del).
*exact(Yf2s en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv
Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone)))))T K V SetRun).
+destruct(Cv tab Reg)as(r0&Ir&E).
exact(Yf3t en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv
Men R ExtEn Ir ltac:(now rewrite E)K Update).
- apply(Yeta w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1&_&_&_&P1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in P1;rewrite H in P1;injection P1 as<-.
destruct(Bounds _ _ Regs)as(Lg&_&Bound).
exact(YetZ w en fin log b len extra tab count h rr key rv Gr Lo Size(Fit h H)
Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(Yoy w fin u _(Ymx fin u FrU)).
apply(Yoy w en fin).
- refine(Yoy w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ymx _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&Ptr0&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0&rr&Hh&Addr&Row&_).
assert(h0=h)by(unfold Yo in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&Ptr0&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YGk low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(YvG en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(YiI en h rr c len Row Seg);unfold YB in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YK2 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbG k _(Ybx k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
apply(Yce fin u FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone& [(off&Ioff&Slot)|(Reg&_)]).
- destruct(YWa off Ioff)as(spec&Tin&Mut&Eq).
rewrite<-Eq in Slot.
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+exact(Yf3Q en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0).
exact(Yf3r en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln
ltac:(intro Bad;discriminate Bad)Tin Slot Men T K V
(or_introl(Yf3q en tab key(Yf2o en tab key(ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone))))))))Ev).
- destruct(Cv tab Reg)as(r&Ir&E).
assert(Arg:Ya en(strlit "t")(Yx r))by(now rewrite E).
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+pose proof(YeZ2 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true
ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf3e en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf3h en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_intror eq_refl)_ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0).
pose proof(YeZ2 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false
ExtEn Ir R Men Arg K(fun _=>ex_intro _ old V)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf3e en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf3h en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_introl eq_refl)_ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End Qb8e.

Module Qb8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QaI Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QkU QaC Qth Qb4H Qxs QaR Qbt Qb8D.
Lemma Yf3v(P:word 64->Prop)(rows:list table_instance):
exists selected,List.NoDup(map Yx selected) /\
(forall r,List.In r selected ->List.In r rows/\P(Yx r)) /\
(forall tab,P tab ->List.In tab(map Yx rows) ->List.In tab(map Yx selected)).
Proof.
induction rows as[|r rows(xs&ND&Sub&Cover)].
- exists[];split;[constructor|split;intros;contradiction].
- destruct(classic(P(Yx r) /\~List.In(Yx r)(map Yx xs)))as[(Yes&Fresh)|Skip].
+exists(r::xs);split;[constructor;assumption|split].
*intros q[<-|I];[split;[now left|exact Yes]|destruct(Sub q I);split;auto;now right].
*intros t Pt[E|I];[now left|right;exact(Cover t Pt I)].
+exists xs;split;[exact ND|split].
*intros q I;destruct(Sub q I);split;auto;now right.
*intros t Pt[<-|I];[apply NNPP;intro N;exact(Skip(conj Pt N))|exact(Cover t Pt I)].
Qed.

Definition YFk {F}(x:state 64 F)tx log b len:=
forall count i hp r,FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n i<w2n count ->
Yj x(YgQ log i)0=Word(Yx r) ->
Yo x hp ->Ybe x hp r ->
~(exists off,List.In off[16;32;48;64] /\Yj x tx off=Word(Yx r)) ->
forall c k,YZ r c k ->YU b len c k.

Import QtN.
Theorem Yf3w {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior owns b len(extra:word 64->Prop):
Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Y7 x bs tx msg fence first owns ->owns b len ->
YFk x tx log b len ->
(forall t,extra t ->Yf1 prior t) ->
(forall hp r,Yo x hp ->Ybe x hp r ->extra(Yx r) ->
forall c k,YZ r c k ->YU b len c k) ->
YetU x log b len extra.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv)
(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)O Sep Regs Clear.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>extra tab \/exists i,w2n i<w2n count/\Yj x(YgQ log i)0=Word tab).
destruct(Yf3v P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as[X|(i&Lt&T)];[exact(Clear hp r H R X c k Seg)|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yj x tx off=Word(Yx r)))as[(off&Io&S)|No].
-- destruct(YWa off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybl x tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Aq).
assert(q=r)by(apply(Ya7 x h hp q r Rq R);congruence).
subst q;exact(Aq b len c k O Seg).
-- exact(Sep count i hp r N Lt T H R No c k Seg).
*apply(Apart log YJ c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;apply Cover;[now left|apply in_map_iff].
destruct(Cv t(Regs t X))as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
intros i tab Lt T;apply Cover;[right;exists i;auto|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->
exists r,Yx r=tab/\List.In r allrows).
{ intros off Io S;destruct(YWa off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybl x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.

Theorem Yf3x {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns b len:
YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
Y7 x bs tx msg fence first owns ->owns b len ->
YFk x tx log b len ->YetV x log b len.
Proof.
intros(prior&R&_)Rt O Sep.
exact(Yf3w x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(fun _=>False)R Rt O Sep ltac:(intros;contradiction)ltac:(intros;contradiction)).
Qed.

Lemma Yf3y {F}(x:state 64 F)log b len extra hp r:
YetU x log b len extra ->Yo x hp ->Ybe x hp r ->
extra(Yx r) ->forall c k,YZ r c k ->YU b len c k.
Proof.
intros(h&items&count&_&_&_&_&Gr&_&_&Cover)H R X.
apply Cover in X;apply in_map_iff in X as(q&Eq&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Ya7 x h hp q r Rq R Eq));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
End Qb8f.

Module Qb8g.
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
Import QaA Qgd Qar QT QdC QSD Qxw Qb4D QaC Qds QkU QQ Qb8e QN QaQ Qct Qqp Qb6 Qb4H Qac Qad Qjh.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem YKS {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
mapped last/\Yaw last/\Yj4 en last/\
Yb6 en last bs tx msg fence first/\YIr en last log.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(Ymx _ _ eq_refl)(conj
(Ya1 en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw&Lw&Pw&Pass&Group).
pose proof(YetO en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YQ _ _ _ _ B Mw)|].
destruct(Yf3u w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu&Pu) &Move&Step).
refine(conj Lu(conj(Yoy en w u Pw Pu)(conj
(YeL en w u bs tx msg fence first Pass Move)_))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw&Keep).
assert(FitW:forall p,Yo w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0&_&_&_&Ptr&_&Lim&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw&Hw&Lhw&_).
unfold Yo in P;rewrite P in Hw;injection Hw as<-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu&Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.

Theorem Yf3z {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yaw en ->YbM bs tx log bo arr floor ->
YrL en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
evaluate(Yh guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->Yaw z/\Yj4 en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(Y1R en z _ Run)as(last&W&_& ->).
destruct(YKS en last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live W)as(_&L&P&_).
exact(conj(Yce last(empty_locals last)eq_refl L)
(Yoy en last _ P(Ymx _ _ eq_refl))).
Qed.
End Qb8g.

Module Qb8h.
Import QY.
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
Import QaA Qb4H Qb8f Qqp Qb8 Qxw Qxs QZ Qap Qb9 Qbz Qaq Qad Qae.
Open Scope N_scope.
Import alignment.

Lemma Yf40 {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
Yrl x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YS bs pl rows n bo arr tx log builder fence first b len ->
YFk x tx log b len.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&
(hp&old&fresh&warm&Lay) &_&Ext&Cv)Ob cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&Aq).
assert(q=r)by exact(Ya7 x hp h q r Rq R A).
subst q;exact(Aq b len c k Ob Seg).
Qed.

Lemma Yf41 {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first:
YrL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YIr x y log ->forall off,off+8<=176 ->Yj y msg off=Yj x msg off.
Proof.
intros Live Pass.
destruct(YetI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof L as(_&_&_&_&_&_&Rt&_).
set(len:=w2n first-w2n fence).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence len)by(right;split;reflexivity).
pose proof(Yf40 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O)as Sep.
pose proof(Yf3w x bs pl rows n bo arr tx log address builder msg fence first prior
(YS bs pl rows n bo arr tx log builder fence first)fence len
(fun _=>False)L Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&old&fresh&warm&Ptr&_&_&_&_&Lo&MsgEnd&First&_&_&_&_&_&_&_&Bounds).
destruct(Bounds _ _ O)as(B&Size&Fit).
assert(U:forall hp,Yo x hp ->w2n fence+len<=w2n hp).
{ intros hp P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-;exact Fit. }
destruct(Pass fence len _ B Size U G)as(_&Keep).
intros off Small;unfold Yj;apply Keep;unfold YB,len;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Lemma Yf42 {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first child:
YrL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
Yj4 x y ->YIr x y log ->YH child ->
Ybg x child msg ->Ybg y child msg.
Proof.
intros Live(High&_)Pass(Scratch&End&_) (Ac&St).
change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->Yaa(memory y)child off=Yaa(memory x)child off).
{ intros off Small;unfold Yaa;f_equal;apply High;change(w2n Yz)with scratchStart;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Yaa(memory y)msg off=Yaa(memory x)msg off).
{ intros off Small;unfold Yaa;f_equal.
exact(Yf41 x y bs pl rows n bo arr tx log address builder msg fence first Live Pass off Small). }
unfold Ybg;rewrite !C,!M by lia;auto.
Qed.
End Qb8h.

Module Qb8i.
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
Import QaA QAZ QLV QsF QK4 QrX Qbj QaI QaR QN Qaq Qas Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.


 
Lemma Yf43 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Y7 s bs tx msg fence first
(YF5(YS bs pl rows n bo arr tx log builder fence first)L).
Proof.
intros(hp&old&fresh&warm&Lay)Ext.
destruct(Ext hp old fresh warm Lay)as(G&Ne).
destruct Lay as(H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q&Q&Seg)]Sr;[exact(proj2(proj1 Gr r I)_ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q))
(fun E=>Ne q r Q I(eq_sym E))_ _ _ _ Seg Sr).
- intros b len[Own|(r&I&Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base&_&Str&Rep).
exact(YcA s hp _ _ _ _ Rep Base Str b len Seg).
Qed.

 
Lemma Yf44 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b len a,List.In r L ->YZ r b len ->YB b len a ->memory t a=memory s a) ->
Y7 t bs tx msg fence first
(YF5(YS bs pl rows n bo arr tx log builder fence first)L) ->
Yue t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h&prev&fresh0&warm0&Init)Ext H Pt Grow Dom Byte Keep
(hq&o2&f2&w2&Hq&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_)
ht old fresh warm Lay.
pose proof(Yc0 s hp h H(proj1 Init))as Eq;subst h.
pose proof(Yc0 t stop hq Pt Hq)as Eq;subst hq.
pose proof(Yc0 t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(Yx7 t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(Yx7 t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(Yx7 t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(YwK s hp _ _ L(fun x I=>in_or_app _ _ _(or_introl I))G0)as Sub.
pose proof(YkD s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->Yav(YZ r)q).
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
pose proof(Cross r q I J(Yx r)88(Yx q)88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YU in Dis;rewrite E in Dis;lia.
Qed.
End Qb8i.

Module QlB.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QJ Qac QU Qa4 Qbe QaX QaY Qgn QY Qap Qar QaF Qcx QjB Qix QlQ Qb8 QkB Qct QdC Qxw QaL QbB.

Open Scope N_scope.

 
Definition Y3b {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,
Yaw s/\YbM bs tx log bo arr floor/\
YrL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first/\
YH child/\Ybg s child msg.
 
Definition Yf45 {F}(s:state 64 F)child:=~YYu s \/Yj s child 160<>panSem.Word(n2w 0).

 
Definition Yf46 {F}(ready mid:state 64 F)(rec child:word 64):Prop:=
YCG mid child/\
(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\
spendable mid child<=spendable ready child.
Definition Yf47 {F}(start:state 64 F)(cut:N):Prop:=
forall fin ready mid child rec,reached QG.entry_call start Qcx.finish_body fin ->YF fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qcx.finish_body fin Ycr ready ->Yl ready=Yl fin ->
Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yj ready child 160=panSem.Word(n2w 0) ->
YCG ready child ->evaluate(Ycr,ready)=(None,mid) ->cut<=clock mid ->Yf46 ready mid rec child.

 
Definition Ygi {F}(start:state 64 F)(cut:N):Prop:=
(forall head pre child,reached QG.entry_call start driver head ->QbB.driver_prefix head pre ->Yao Yar pre=true ->
cut+1<=clock pre ->YF(dec_clock pre)child ->YCG(dec_clock pre)child) /\
(forall head pre site fin child,reached QG.entry_call start driver head ->QbB.driver_prefix head pre ->Yao Yar pre=true ->
cut+1<=clock pre ->follows_route Yv3 YV(dec_clock pre)Yl0 site ->Yl fin=Yl site ->
reached QG.entry_call start Qcx.finish_body fin ->YF(dec_clock pre)child ->
Yf45(dec_clock pre)child ->Y3b(dec_clock pre)child) /\
Yf47 start cut.
End QlB.

Module Qw6.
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
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qa5 Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QaH QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq.

Import QHZ Qax4 QaxU QaxZ QaxX Qax3 Qax5 QKz QHy QCF Qaa QED Qbz Qap QDy QhE QDO QaR Qbi QaxO QaxW.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qcb Qpc QfE Qex Qan QrX QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QaC QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD Qds QKh QJ2 QKz QiH Qab QIN Qw2 QEE Qac Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qag QOH QlP QoX Qkk QaO QP0 QO2 Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQy Qjh Qzu QNw QkU QPm QNN QO7 QQr Qxw QSD Qayd QHy QED QDy QCF QtN Qaq Qth QZ Qd1.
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
Import QaA Qgd Qar QT QdC QSD Qxw Qb4D QaC Qds QkU QQ Qb8e QN QaQ Qct Qqp Qb6 Qb4H Qac Qad Qjh QY.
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
Import QaA Qb4H Qb8f Qqp Qb8 Qxw Qxs QZ Qap Qb9 Qbz Qaq Qad Qae.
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
Import QaA QAZ QLV QsF QK4 QrX Qbj QaI QaR QN Qaq Qas Qad QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm QaA QbG QcW.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qap Qb9 QhE Qacp Qbz QaxW QaR Qw2 QDy QtN QaxV QaQ QED QCF QHy Qawe QHZ Qb08 QkU QaC QaxO Qax2 QzD Q7x Qb8g Qb8h Qb8i Qmc Qd5 Qgd Qb8 QkB QlB.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yf48 {F}(u v:state 64 F)tx floor log buf address prior count(initial:word 64)child warm_floor a b:
mapped u ->w2n tx+72<=w2n address ->w2n initial<=YbE ->Yo u warm_floor ->YH child ->
FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->
YOl u tx floor log buf address prior(w2n count) ->
Yss u log(w2n initial)(Yv6 u tx address prior) ->YeT u warm_floor child a b ->
(forall en hp outer rows,Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)u) ->
YmG u tx hp log buf outer rows ->Yx outer=address ->
(forall ptr,Yf1 rows ptr<->Yf1 prior ptr) ->
exists bs msg fence first owns,Y7 en bs tx msg fence first owns/\
(forall r,List.In r rows ->forall c n,YZ r c n ->owns c n) /\
Yaa(memory en)child 168=Yaa(memory en)msg 152/\Yaa(memory en)child 176=Yaa(memory en)msg 160) ->
evaluate(journal_body,u)=(None,v) ->YeT v warm_floor child a b/\(forall x,w2n Yz<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner)Hist Warm Sites Run.
pose proof Dir as(_&_&_&_&H&Fit&J&_& (R&L&_) &_).
assert(At0:warm_floor=hp)by(unfold Yo in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(YiI u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite<-Id in Ord;lia).
destruct(YeLZ u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en&fin&out&T&K&Before&After&Branch).
pose proof(YeLk u u log(w2n count)(w2n initial)_ Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab&key&val&Tab0&Key0&Val0&Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(YeLU u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:YeLp u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:YeT en warm_floor child a b)by exact(YdEg u en warm_floor child a b(f_equal(@memory _ _)Before)(f_equal(@memaddrs _ _)Before)(f_equal(@be _ _)Before)Warm).
assert(Lift:(YeT fin warm_floor child a b/\
(forall x,w2n Yz<=w2n x ->memory fin x=memory en x)) ->
YeT v warm_floor child a b/\(forall x,w2n Yz<=w2n x ->memory v x=memory u x)).
{ intros(Rows&High);split.
- exact(YdEg fin v warm_floor child a b(f_equal(@memory _ _)After)(f_equal(@memaddrs _ _)After)(f_equal(@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At&Del)|(At&SetRun&V)].
all:assert(Known:Yv6 en tx(Yx outer)rows tab key);
[destruct Allowed as[(off&Ix&Slot)|[Eq|Reg]];
[left;exists off;split;[exact Ix|];
refine(YeMX u en tx log off tab _ _ _ Entry Slot);
[pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qbi.YbD _ _ _ _ At)]
|right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeMs en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeMp en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeMs en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeMp en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.

Lemma Yf49 {F}(x y:state 64 F)bs tx msg fence first owns i:
Yl y=Yl(set_global journal_key(ValWord i)x) ->
Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.
Proof.
intros Fr(hp&old&fresh&warm&H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with|-context[if ?c then _ else _]=>destruct c as[E|E]end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(YaR x base)specs items ->List.Forall2(YaR y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items((Ma&Ce) &W)All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold Yj in*;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold Yo in*.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(YkD x y hp hp _ _ Gr(N.le_refl _)Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.

 
Theorem Yf4A {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:
let builder:=BuilderKeyBuffer buf in
mapped e ->Yaw e ->YbM bs tx log bo arr floor ->
YrL e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YH child ->Ybg e child msg ->YCG e child ->
witer QkU.journal_guard journal_body e last ->
YCG last child/\(forall x,w2n Yz<=w2n x ->memory last x=memory e x) /\
mapped last/\Yaw last/\Ybg last child msg/\
YrL last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml(h0&a&b&Room&Seed)W.
pose proof Live as(rn&prior&L&Rn&Cap&Dir&Hist&Rt&Own&Ext&Cv).
assert(Low:88<=w2n log/\88<=w2n tx/\w2n tx+72<=w2n address/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
YS bs pl rows n bo arr tx log builder fence first log YJ).
{ destruct Bounds as(Before&After&Bo&Arr&_).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2&os2&fs2&ws2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1&os1&fs1&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow&TxLow&Ord&Before&After&Regs).
assert(Heads:forall w,witer QkU.journal_guard journal_body e w ->
mapped w/\Yaw w/\(forall x,w2n Yz<=w2n x ->memory w x=memory e x) /\Ybg w child msg/\
YrL w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(YKS e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw&Lw&Pw&_&Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(Yf42 e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml)_)))).
exact(YedU e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer QkU.journal_guard journal_body e w ->YeT w h child a b ->
exists top,Yo w top/\YeT w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_&_&_& (Ac&St) & (_&_&Lw&_&_&_&_&Rw&_&Ew&_)).
pose proof(Yf43 w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top&_&_&_&Ht&_);exists top;split;[exact Ht|].
exact(YxN w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer QkU.journal_guard journal_body e w ->exists h,YeT w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h&R);destruct(Rebase w h Wi R)as(top&Ht&Rt0).
destruct(Heads w Wi)as(Mw&_&_&Lk&Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(YfQ journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(Y79 w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count&pr&Lw&Cw&Capw&Dw&Hw&Rw&_&Ew&Cvw).
destruct(YapJ w wv G Nz)as(snap&value&_&Found&Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(Yf48(dec_clock w)u tx first log(n2w 0)address pr count count child top a b
Mw Ord Capw Ht Fc Cw _ Dw Hw(YdEg w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0)_ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(Yea0(dec_clock w)bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_&_&_&_&Hn&_&_&_& (_&_&Rk&_) &_).
pose proof(Yf43(dec_clock w)bs pl rows n bo arr tx log builder msg fence first _ Rw(Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(YF5(YS bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(Yau r=32))rws)).
split;[exact(Yf49(dec_clock w)en bs tx msg fence first _ _ Fr G2)|split].
+intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h&R);destruct(Heads last W)as(Ml' &Ll&High&Lk&Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.

Lemma Yf4B {F}(x y:state 64 F)child:Yl y=Yl x ->Y3b x child ->Y3b y child.
Proof.
intros E(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Yce x y E Links)(conj Bounds(conj(Y79 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live)
(conj Fc(Ynu x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem Yf4C {F}(e last:state 64 F)child:
mapped e ->Y3b e child ->YCG e child ->witer QkU.journal_guard journal_body e last ->
YCG last child/\(forall x,w2n Yz<=w2n x ->memory last x=memory e x) /\Y3b last child.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml)Seed W.
destruct(Yf4A e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R&High&_&Ll&Lk&Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End Qw6.

Module Qb8j.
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
Import QJ Qaf Qac QT QN Qhu Qay Qam Qdk QaEz QaB QcK QU QQ QaK QaG QZ Qaa QaF Qi3 Q5p Qr6 Qe3 QdQ.
Open Scope N_scope.
Import Parameters.
Import QG QiS QadK QBD QkU QaD Qdh Qbv Qg7 Qabt QgH QadL QadM Qaj Qai QbH Qab QA4 Qav QjW QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import QadN QoR Qd1 Qaw QaZ Qak Qdb Qao QcR.
Lemma Yf4D {F}(s t:state 64 F)(P:state 64 F->Prop)lower:
code s=Yi ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qd1.epilogue_call s q x ->
YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->P call ->P z) ->
evaluate(Qd1.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached Qd1.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkC _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydq _ _ _ _ _(fun x y v H=>Yio p eq_refl x y _ H)Body)as(mid&Choose&End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yl(set_locals(locals s)z)=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbC _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(YkC _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
End Qb8j.

Module Qb8k.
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
Import Qae QY QN Qth QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qcp Qad QIE Qaq Qw2 QGp QCF.
 
Lemma storage_only {F}(s:state 64 F)tx hp log buf outer rows:
let xs:=List.filter(fun r=>bool_decide(Yau r=32))rows in
YmG s tx hp log buf outer rows ->
YmG s tx hp log buf outer xs/\
(forall ptr,Yf1 xs ptr<->Yf1 rows ptr).
Proof.
intros xs(Ts&Slot&Base&Al&H&Max&J&Cap& (Ro&Lo&Items&Ne) &ns&next&N1&N2&Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,Yf1 xs ptr<->Yf1 rows ptr).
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

Theorem Yf4E {F}(s t:state 64 F)tx floor log buf address prior count hp stop:
YOl s tx floor log buf address prior count ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall i off,w2n i<count ->off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off) ->
(forall r,YaP s hp r ->
(Yj s tx 32=Word(Yx r) \/Yf1 prior(Yx r)) ->
forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YOl t tx floor log buf address prior count.
Proof.
intros(h&outer&rows&Reg&Grow&Id&Dir&Ptr&Keys&Inner)H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_& (_&Slot) &_&Al&P&Lim&_&_& (R&_&Items&_) &_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D&Eq).
set(xs:=List.filter(fun r=>bool_decide(Yau r=32))rows)in*.
assert(Key:forall r,YkS s log count hp r ->YkS t log count stop r).
{ intros r;apply(YKZ s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt[->| ->];apply Jc;lia.
- intros k(endp&A&B&C&Dk&E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(YeLK s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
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
End Qb8k.

Module QrP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas Qaq QY QT.
Open Scope N_scope.
Import QLH.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import Qb9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QkU QaC Qth Qxs Qbt Qb8D Qb8k QML QAZ Qd5 Qcp QZ Qb4C QtN QCF QED QDy QaI.
Definition Ybw {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=
exists prior,(
exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbE/\
YOl x tx floor log kbuf address prior(w2n rn) /\
Yss x log(w2n rn)(Yv6 x tx address prior) /\
Yam x bs pl rows n bo arr tx log builder msg fence first/\YtQ x tx log/\
Yue x bs pl rows n bo arr tx log builder msg fence first L/\
(forall p,Yf1 prior p ->exists q,List.In q L/\Yx q=p)) /\YQP lo prior.

 
Theorem Yf4F {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall a,YB log YJ a ->memory t a=memory s a) ->
(Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yue t bs pl rows n bo arr tx log builder msg fence first L/\
forall r,List.In r(L++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)
Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et&Row).
assert(Txc:forall i,i+8<=72 ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply TxK;unfold YB;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt O;destruct(YxY log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yj;apply Keep.
unfold YB;rewrite Yq by lia;lia. }
assert(Member:forall off r,List.In off[16;32;48;64] ->Yj s tx off=Word(Yx r) ->YaP s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(YWa off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybl s tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(Ya7 s hp hp q r(proj1(proj1 Gr q
(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(Yf4E s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto)Slot R)|left].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya7 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeZi s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.

Theorem Yf4G {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall a,YB log YJ a ->memory t a=memory s a) ->
(Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yue t bs pl rows n bo arr tx log builder msg fence first L/\
forall r,List.In r(L++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YjT t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(Yf4F s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End QrP.

Module Qb8l.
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



Import QaA QbA Qb7x Qbd QbR Qar Qd7 Qje QmQ QcF QY QdV Qcl Qd5 QQ Qbc Qbb Qbs Qb9 QVx Qbj QaI Qyk Qaq Qas Qy6 Qad Qa5 Qbt QaW Qcj Qae.
Open Scope N_scope.
Theorem Yf4H {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
List.Forall2(YaR t bs)(block_rows++[YaF])os ->
(forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(YaR s bs)(block_rows++[YaF])os ->
List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybe s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(Ysz s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(Ysz s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_&_&_&_&_&Cat).
pose proof(YuU s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:YaB t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);destruct(Yda s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+exact BlockWord.
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFW s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.

Import lemmas.
Import panLang.
Import Parameters.


 
Theorem Yf4I {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
Ygl t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first top old fresh warm ->
(forall r b len a,List.In r((old++fresh)++warm) ->YZ r b len ->YB b len a ->memory t a=memory s a) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bt&Tt&Wt&_).
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybe s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0&o&f&w&Ptr&_&_&_&_&_&_&_&_&_&O1&F1&W1&G1&U&Bounds).
assert(h0=hp)by(unfold Yo in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->Ybe s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(Ysz s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(Ysz s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(Ysz s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj(proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj(N.le_trans _ _ _ FH(proj1 Span))_)))))))).
destruct Post as(_&_&_&_&_&_&_&_&BG' &TG' &_).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _(conj U _))))))).
+exact(YkD s t hp top _ _ G1(proj1 Span)Dom Be LK).
+intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->Ybe s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf4H s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a(in_or_app _ _ _(or_introl I))Seg C).
+assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;destruct(Yda s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YB in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post
as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(Ysz t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Ysz t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.

Theorem Yf4J {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(Yf4I s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm
M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(YqN s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.

Lemma Yf4K {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(k:word 64)size:
mapped s ->YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) ->
(exists b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len/\
w2n b<=w2n k/\w2n k+size<=w2n b+len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n k)size ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair(hp&old&fresh&warm&Lay)FL Arr Tx High Gap(b&len&R&Low&End)G D B W.
pose proof Lay as(H&A&Cap&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
refine(Yf4J s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm
M Pair Lay _ A(conj(N.le_refl _)Cap)_ _ _ _ D B FL Arr Tx _ _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a[Bs|[T|[Msg|(r&c&l&I&Seg&Cell)]]];apply W;unfold YB in*;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold YU in Apart;lia.
Qed.
End Qb8l.

Module Qb8m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY QT QML QAZ QrP Qb8k QZ QaC Qth QkU Qd5 Qb9 Qaq Qas Qcp.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).

 
Definition Yf4L {F}(s t:state 64 F)tx hp:=
forall off r,List.In off[16;32;48;64] ->Yj s tx off=Word(Yx r) ->YaP s hp r ->
forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.

Theorem Yf4M {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ygl t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->
w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall a,YB log YJ a ->memory t a=memory s a) ->
Yue t bs pl rows n bo arr tx log builder msg fence first L ->
Yf4L s t tx hp ->
(forall r,List.In r L ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)
Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply TxK;unfold YB;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt O;destruct(YxY log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yj;apply Keep.
unfold YB;rewrite Yq by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(Yf4E s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R[Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto)Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya7 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeZi s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.
End Qb8m.

Module Qb8n.
Import Base.
Import words.
Import panSem.
Import QAZ Qd5 QaI QaA Qbs Qbj Qas Qaq Qa5.
Open Scope N_scope.

Theorem Yf4N {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:
YcY s hp(YS bs pl rows n bo arr tx log builder fence first)group ->
List.In r group ->YZ r b len ->
w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base&_&Stride&Ready) &Sep).
pose proof(YcA s hp _ _ _ _ Ready Base Stride b len Seg)as(Low&Width&End).
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
pose proof(Sep(n2w 88)_ b len Prefix Seg)as Apart.
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.

Theorem Yf4O {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
List.In r(L++(old++fresh)++warm) ->YZ r b len ->
w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group&_).
eapply Yf4N;[exact Group|exact Member|exact Seg].
Qed.

Import QOX QFX Qad Qae Qcp QzD Qw2 QY QaH Qdj.

Theorem Yf4P {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n log ->Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n bs<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Log Fp.
change(Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&Group&_).
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YB in*;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- pose proof(Yf4O s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yx r) /\YaP s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb8n.

Module Qb8o.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

 
Theorem Yf4Q {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "src")(Yx src) ->Ya en(strlit "dst")(Yx dst) ->
List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->
Yhz s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
exists h a,w2n hp<=w2n h/\Yhz t h owns bs ts arr old(o1++YdA dst a::o2) /\
YaB t h(YdA dst a) /\
forall b n x,YmT owns(old++o1++o2)b n ->YB b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:YcY en hp owns(dst::rows)).
{ apply(YU9 s en hp owns _ Fen);exact(YeZ5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yav(YB2 bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,YB2 bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc6;lia. }
destruct(YeyH initial en fin hp owns(YB2 bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(Yl t)=be(Yl s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YP _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yap _ _(proj1 union_keeps_records)(union_body,en)(YP _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++YdA dst a::o2).
assert(InEq2:forall x,List.In x(YdA dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
assert(ReadyT:YaB t h(YdA dst a))
by(change(YaB(Yl t)h(YdA dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YeyL s t bs _ old old);[|exact Bind|apply YeyM].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YeyD spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
assert(Cell:Yj t ts(record_offset spec)=Word(Yx q)).
{ unfold Yj in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YCe spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(YdA dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:YaB s hp r)by exact(ReadyOld r I).
destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeZ5 t h owns _ _ InEq2);exact(YU9 fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qb8o.

Module Qb8p.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ Qvw Qec Qej QaH QaE4 Qn8 QgM QaZ.
Open Scope N_scope.
Local Opaque Yi guestAst.

 
Definition Y7n {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=
exists count order nodes,Yan s tab 24 count/\Yan s tab 48 order/\Yan s tab 40 nodes/\
forall j,w2n j<w2n count ->exists i v,memory s(Yfl order j)=panSem.Word i/\
memory s(YbO nodes i(n2w 8))=panSem.Word v/\P v.

Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Opaque evaluate.

Lemma loaded_word {F}(s:state 64 F)e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->
eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite M in L;injection L as<-;reflexivity|discriminate L].
Qed.

Theorem Yf4R {F} (s t:state 64 F)tab nodes ord index leaf w ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yan s tab 40 nodes ->Yan s tab 48 ord ->
memory s(Yfl ord index)=Word leaf ->
memory s(YbO nodes leaf(n2w 8))=Word w ->
evaluate(Ybkb,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I[ND NC]O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One Ybkc)=Some vl)in L.
pose proof(Ybkd _ _ _ _ _ T I O Cell vl L)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s)))in*.
assert(Ta:Ya a(strlit "t")tab)by(do 3(apply Yat;[discriminate|]);exact T).
assert(La:Ya a(strlit "leaf")leaf)by(do 2(apply Yat;[discriminate|]);apply YaS).
assert(A:eval a(Op Add[Yez 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)])
=Some(ValWord(YbO nodes leaf(n2w 8)))).
{ cbn[eval extra.OPT_MMAP];rewrite(Ydg a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(YbO nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[Yez 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v)in V.
pose proof(loaded_word a _ _ w v A Val V)as ->.
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
eexists;reflexivity.
Qed.

 



Lemma Yf4S {F}(s t:state 64 F)tab P:
memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->Y7n s tab P ->Y7n t tab P.
Proof.
intros D Mem(count&order&nodes& (CD&CC) & (OD&OC) & (ND&NC) &Each).
exists count,order,nodes;unfold Yan,Yj in*;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i&v&A&B&Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qb8p.

Module Qb8q.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ Qvw Qec Qej QaH QaE4 Qn8 QgM QaZ.
Open Scope N_scope.
Import Qb8p Qaqf QFJ Qax QawP Qeu Qyg Quz QbC.
Local Opaque Yi guestAst.

 
Definition Yf4T(p:prog 64):=match p with
|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer")
|_=>false end.
Example storage_local_checks:
forallb(YaG Yf4T Ye1f)(functions guestAst)=true/\
local_path_check(strlit "outer")Ye1f storage_loop=true/\local_path_check(strlit "bouter")Ye1f storage_loop=true/\
Yf4T storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=YWk.
Proof. reflexivity. Qed.

Definition Yf4U:exp 64:=match YvK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf4V:exp 64:=match YeyQ YvK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf4W:exp 64:=match YeyQ(YeyQ YvK)with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf4X:exp 64:=match YeyQ(YeyQ(YeyQ YvK))with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example storage_declarations:
YvK=Dec(strlit "outer")One Yf4U(Dec(strlit "bouter")One Yf4V
(Dec(strlit "cap")One Yf4W(Dec(strlit "i")One Yf4X storage_seq))) /\
Yf4U=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\
Yf4V=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yf4Y {F}(s4 s:state 64 F)k:
code s4=Yi ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->
FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed&Lo&Lb&Mark).
destruct K as[-> | ->].
- exact(YbkG Yf4T Ye1f _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(YbkG Yf4T Ye1f _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.

 
Theorem Yf4Z {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop)ret:
code start=Yi ->reached root start YvK y ->
(forall o b,eval y Yf4U=Some o ->eval y Yf4V=Some b ->P o b(Yl y) /\
forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->
FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YXH r ->
P o b(Yl s) ->P o b(Yl t)) ->
evaluate(YvK,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(Yl z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_&Sq&Sl&Se).
destruct storage_declarations as(S1&_&_).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1&l1&O1&_&R1&E1& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2&l2&O2&_&R2&E2& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3&l3&_&_&R3&E3& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4&l4&_&_&R4&E4& ->).
assert(Ob:eval y Yf4V=Some v2)by(rewrite<-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py&Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y))))in*.
assert(C4:code s4=Yi)by exact(YP _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:YFp storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(Yn _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(Yf4Y s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(Yf4Y s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(YbkE storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite<-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(Yl u));exact(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py).
- pose proof(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _<-.
exact Pu.
Qed.

Lemma Yf4a {F}(s:state 64 F)g base w:
FLOOKUP(globals s)g=Some(ValWord base) ->
eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->Yj s base 32=panSem.Word w.
Proof.
intros G Read;apply(Ymk s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

 
End Qb8q.

Module Qb8r.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ Qvw Qec Qej QaH QaE4 Qn8 QgM QaZ.
Open Scope N_scope.
Import Qb8p Qb8q QawP QawM Qeu QfF QJ QcD Qac Quz QaE4.
Local Opaque Yi guestAst evaluate.

Example item_read_only:Ylx no_reads(Yh guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma item_result {F}(s t:state 64 F)tab index P ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Y7n s tab P ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w] /\P w.
Proof.
intros T I(count&order&nodes&C&O&N&Each)Run.
destruct(Ybkh s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf4R s t tab nodes order index leaf w _ T I N O Cell Val Tail)as(k& ->).
exists k,w;split;[reflexivity|exact Pw].
Qed.

 



Lemma Yf4b {F}(u z:state 64 F)r:
evaluate(YeIi,u)=(r,z) ->YXH r ->
Yl z=Yl u \/
exists w r1 z1,eval u YeIh=Some(ValWord w) /\w<>n2w 0/\
evaluate(YKD,u)=(r1,z1) /\YXH r1/\Yl z=Yl z1.
Proof.
intros E N;unfold YeIi in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If YeIh YKD Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u YeIh)as[[[w]| | ]|]eqn:G;
try solve[injection B as<- <-;injection E as<- <-;exact(False_ind _ N)].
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

 
End Qb8r.

Module Qb8s.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj QY.
Import lemmas.
Import Qb8p Qb8q Qb8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yf4c {F}(s t:state 64 F)hp r P:
Y7n s(Yx r)P ->Ybe t hp r ->memaddrs t=memaddrs s ->
(forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->
Y7n t(Yx r)P.
Proof.
intros(count&order&nodes&C&O&N&Each)(Base&W&Wide&Rep)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=YcZ a)in*.
pose proof(YcA t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min&_&_&_&End&pos&next&live&slots&Lay&_&_&_&Next&Live&Shape).
destruct Lay as((Head&NodeEnd&OrderEnd) &_&_&Pc&_&_&_&_&Nd&Count&Ord).
assert(Slot:forall off v,off<=48 ->Yan s(Yx r)off v ->Yan t(Yx r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj in*;rewrite<-V;apply(Keep(Yx r)88);[left;auto|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
assert(OrdKeep:memory t(Yfl(array_order a)j)=memory s(Yfl(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold YB,Yfl;fold a;rewrite<-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as<-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite<-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YB;fold a;rewrite(Yq7 _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8||idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.

Import Qmn Qnq QfK QBa QdM QoX Qabg QcN QaE4 QCS QawP QawM QfF Qeu QcD Qac Quz Qvw.

 
Lemma Yf4d {F}(s t:state 64 F)tab index keys stride P ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yan s tab 32 keys ->Yan s tab 8 stride ->Y7n s tab P ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w/\YhY s tab key.
Proof.
intros T I K S(count&order&nodes&C&O&N&Each)Run.
destruct(Ybkh s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf4R s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k& ->).
destruct(Ybke s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v&Ev).
injection Ev as ->_.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.

 
Lemma Yf4e {F}(s:state 64 F)hp r P:
YaB s hp r ->Yhc s(Yx r)(n2w(Yau r)*n2w 8)%w P ->
Ysv s(Yx r)P.
Proof.
intros(_&_&_&Cont)(nodes&next' &N40&N64&Alloc).
destruct Cont as(_&_&_&_&_& [(_&_&Empty)|(pos&next&RR&_)]);[left;exact Empty|right].
pose proof RR as((Lay&Head) &_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_&Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as<-.
apply(YbmI _ _ _ _ _ _ _ _ _ _ P RR).
rewrite<-word_mul_n2w;exact Alloc.
Qed.

 
Definition Y06(others:list table_instance)(v:word 64):=
exists q,List.In q others/\Qas.Yx q=v/\Yau q=32.
Definition YHY {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=
exists q,List.In q others/\Qas.Yx q=v/\Yau q=32/\YaB s hp q.
Definition Yf4f {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=
exists h old others(Src:word 64->Prop)bw ow,Yhz s h owns bs ts arr old others/\
b=ValWord bw/\Yj s bs 32=panSem.Word bw/\o=ValWord ow/\Yj s ts 32=panSem.Word ow/\
(forall v,Src v ->Y06 others v/\v<>ow) /\
Yhc s bw(n2w 20*n2w 8)%w(fun v=>YHY s h others v/\~Src v/\v<>ow) /\
Y7n s ow Src/\(forall r,List.In r old ->Yx r=bw ->YCB s r).
Definition YPS {F} owns bs ts arr o b(s:state 64 F):=exists x,Yl x=Yl s/\Yf4f owns bs ts arr o b x.

Lemma Yf4g {F} owns bs ts arr o b(s t:state 64 F):
Yl t=Yl s ->YPS owns bs ts arr o b(Yl s) ->YPS owns bs ts arr o b(Yl t).
Proof. intros E(x&Fx&I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.

 
Definition Yf4h {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=
exists x h old others(Src:word 64->Prop)bw ow,Yl x=Yl s/\Yhz x h owns bs ts arr old others/\
b=ValWord bw/\Yj x bs 32=panSem.Word bw/\o=ValWord ow/\Yj x ts 32=panSem.Word ow/\
(forall v,Src v ->Y06 others v/\v<>ow) /\
Yhc x bw(n2w 20*n2w 8)%w(fun v=>YHY x h others v/\~Src v/\v<>ow) /\
Y7n x ow Src/\(forall r,List.In r old ->Yx r=bw ->YCB x r) /\
Src src/\YhY x ow key.

Lemma Yf4i {F}(s:state 64 F)hp r:
Ybe s hp r ->
exists keys stride,Yan s(Yx r)32 keys/\Yan s(Yx r)8 stride.
Proof.
intros(_&_&_&Rep);destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&S8&S32&_&_&_);do 2 eexists;exact(conj S32 S8).
Qed.

 
Lemma Yf4j {F}(s:state 64 F)h owns bs ts arr old others ow:
Yhz s h owns bs ts arr old others ->Yj s ts 32=panSem.Word ow ->
exists q,List.In q others/\Yx q=ow/\Ybe s h q.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&_&Tx&_& (Items&_) &_).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q&In& ((_&Slot) &_)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.

Lemma Yf4k {F}(x y:state 64 F):Yl x=Yl y ->memaddrs y=memaddrs x/\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.

Lemma slot_same {F}(x y:state 64 F)tab off v:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yan x tab off v ->Yan y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold Yj in*;rewrite M;exact C]. Qed.

Lemma Yf4l {F}(x y:state 64 F)tab key:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YhY x tab key ->YhY y tab key.
Proof.
intros D M(i&count&keys&stride&ord&leaf&C&L&K&S&O&Cell&E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|
split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.

 
Theorem Yf4m {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:
code start=Yi ->
(forall u v r flag key src,reached root start YKD u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKD,u)=(r,v) ->YXH r ->
Yf4h owns bs ts arr o b key src(Yl u) ->YPS owns bs ts arr o b(Yl v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->YXH r ->
YPS owns bs ts arr o b(Yl s) ->YPS owns bs ts arr o b(Yl t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YP _ _ C0 _ _ R)as C.
unfold YWk in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeIj s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeIi,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yl u0=Yl en)
by exact(YB9(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qb8r.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Ru:reached root start YeIi u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yl z'=Yl u ->YPS owns bs ts arr o b(Yl z')).
{ intros z' Fz;apply(Yf4g _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yf4b u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)];
[change(YPS owns bs ts arr o b(Yl z));exact(Back z Fz)|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf4k x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf4j x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf4i x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y7n en ow Src)by exact(Yf4S x0 en ow Src Dm Mm Iv).
destruct(Yf4d en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeIh eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YKD u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ YKD panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YPS owns bs ts arr o b(Yl z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qb8r.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf4k en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf4l en x0 _ _ Dx Mx Krow)].
Qed.

 
Lemma YXz {F}(s t:state 64 F)hp r:
YaB s hp r ->YCB s r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->YCB t r.
Proof.
intros(Base&W&Wide&Cont)L Dom Byte Keep.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Head:w2n(Yx r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay&_&_)|(pos' &next' & ((Lay&_) &_) &_)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos&next&live&tag&slots&root&P&Lr)].
- left;unfold Yd6,Yj in*;rewrite<-Empty;apply(Keep(Yx r)88);[left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(Yd78 s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qb8s.

Module Qb8t.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw Qb8o Qb8q Qb8r Qb8s Qb8p QawP QawM Q3f QWv Qvy Quz QfF QbD QawK QawJ QF2.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).




Lemma Yf4n {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->
body=get_body/\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(Ye9 a(eq_sym H))as[bw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(Ye9 k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Import Qmn Qnq QfK QBa QdM Qbf Qej Qad Qdj.

 
Lemma Y5I {F}(s t:state 64 F)hp r bits P:
YaB s hp r ->Yhc s(Yx r)bits P ->memaddrs t=memaddrs s ->
(forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a) ->
Yhc t(Yx r)bits P.
Proof.
intros(Base&W&Wide&Cont)(nodes&nx&N40&N64&Alloc)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=YcZ a)in*.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Ranges:YlW(Yx r)(array_nodes a)(array_order a)cap/\
exists next,Ydf s(Yx r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1/\
Yan s(Yx r)40(array_nodes a)).
{ destruct Shape as[(Lay&Hd&_)|(pos&next& ((Lay&Hd) &_) &Nx&_)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns. }
destruct Ranges as((Head&NodeEnd&OrderEnd) &next&Hd&Nx&Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_&Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as<-.
assert(Slot:forall off v,off+8<=88 ->Yan s(Yx r)off v ->Yan t(Yx r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj in*;rewrite<-V;apply(Keep(Yx r)88);[left;auto|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->
memory t(YbO(array_nodes a)i(n2w off))=memory s(YbO(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YB;rewrite(Yq7 _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia)N40)|split;[exact(Slot 64 _ ltac:(lia)N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold Yfq in*;
[rewrite<-NodeKeep by lia;exact L24|rewrite<-NodeKeep by lia;exact L8].
Qed.

Lemma Ysf {F}(s t:state 64 F)hp h q:
YaB s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YZ q b n ->YB b n a ->memory t a=memory s a) ->YaB t h q.
Proof.
intros(Base&W&Wide&Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfF s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.

 
Lemma Y0C {F}(s:state 64 F)h owns bs ts arr old others bw:
Yhz s h owns bs ts arr old others ->Yj s bs 32=panSem.Word bw ->
exists rb,List.In rb old/\Yx rb=bw/\Yau rb=20/\YaB s h rb.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybl s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> & ((_&Slot) &Bytes&_)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.

Lemma Yf4o {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->
body=union_body/\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\
FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(Ye9 a(eq_sym H))as[dw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(Ye9 k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Lemma Yf4p {F}(x y:state 64 F)tab P:
Yl x=Yl y ->Ysv x tab P ->Ysv y tab P.
Proof. intros E O;change(Ysv(Yl y)tab P);rewrite<-E;exact O. Qed.

Lemma YUR {F}(s:state 64 F)tab bits(P Q:word 64->Prop):
(forall v,P v ->Q v) ->Yhc s tab bits P ->Yhc s tab bits Q.
Proof. intros PQ(nodes&next&N&X&A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.

Lemma Yf4q(o1 o2:list table_instance)q a q':
List.In q'(o1++q::o2) ->
(q'=q/\List.In(YdA q a)(o1++YdA q a::o2)) \/(q'<>q/\List.In q'(o1++o2) /\List.In q'(o1++YdA q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.

Lemma Yf4r {F}(x:state 64 F)k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma Y47 {F}(x:state 64 F)k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.

Lemma Yf4s {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:
Yhz s hp owns bs ts arr old others ->owns base len ->off+8<=len ->
(forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x) ->
Yj t base off=Yj s base off.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&Bounds&_)O Small Keep.
destruct(Bounds base len O)as(Lo&_&Up).
unfold Yj;apply(Keep base len);[left;exact O|].
unfold YB;rewrite Yq by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.

 
Import Qkj.
Definition Yf4t {F}(initial:state 64 F)owns bs ts arr o b:=
forall u2 v2 r2 flag key src,reached QG.entry_call initial YYi u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 YOM=Some(ValWord(n2w 1)) ->
evaluate(YYi,u2)=(r2,v2) ->YXH r2 ->
Yf4h owns bs ts arr o b key src(Yl u2) ->YPS owns bs ts arr o b(Yl v2) /\Yb8 owns(Yl u2)(Yl v2).

Theorem Yf4u {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->Yf4t initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial YKD u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKD,u)=(r,v) ->YXH r ->
Yf4h owns bs ts arr o b key src(Yl u) ->YPS owns bs ts arr o b(Yl v) /\Yb8 owns(Yl u)(Yl v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(YP _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YKD in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf4n u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ YeIc u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YH2 m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(YeIc,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial YeIc u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yl g0=Yl eg)by exact(Yyj eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial YYi u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))YYi u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold YeIc in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with YYi in Cont.
destruct(evaluate(YYi,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(YPS owns bs ts arr o b(Yl z2) /\Yb8 owns(Yl u)(Yl z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y47 by congruence;rewrite Y47 by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y47 by discriminate;apply Yf4r. }
assert(G:eval u2 YOM=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YOM;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{  
assert(Back:Yl u=Yl u2)by(change(Yl u=Yl g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yl u=Yl g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold YYi in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YOM Ybly Ybm0,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Ybm0 in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf4r;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial Yblz u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YP _ _(proj1 M)_ _ Ru3).
unfold Yblz in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(Yf4o u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in*.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YPS owns bs ts arr o b(Yl fin) /\Yb8 owns(Yl u)(Yl fin)).
assert(Ren:reached QG.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yl u3=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx0:Yl en2=Yl x0)by(rewrite Fx;change(Yl u3=Yl u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YHY x0 h others v/\~Src v/\v<>ow)in Own.
destruct(Y0C x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:Ysv x0 bw P).
{ pose proof(Yf4e x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:Ysv eg bw P)by(apply(Yf4p x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YLz eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YND eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf4r in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y47 by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yx qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yx q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(Yf4Q initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer
ltac:(rewrite Bqs,Bq;reflexivity)Rq T Run2)as(h' &a&Grow&T2&Ready2&Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&OB&OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++YdA q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(Yf4s x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia)Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(Yf4s x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' &Iq' &A' &B') &Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(Yf4q o1 o2 q a q' Iq')as[(-> &I2)|(_&_&I2)].
- exists(YdA q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(YUR fin bw _ P);[|rewrite<-Arb;apply(Y5I x0 fin h rb _ P Rrb);
[rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' &Iq' &A' &B' &R') &NS&NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(Yf4q o1 o2 q a q' Iq')as[(-> &I2)|(_&I1&I2)].
- exists(YdA q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(Ysf x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_&_&_&_&_&_&_&ReadyOld&_).
split;[|intros r' Ir Ar;apply(YXz x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(Yf4j fin h' owns bs ts arr old _ ow T2
ltac:(rewrite(Yf4s x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co))as(qt&Iqt&Aqt&Rqt).
rewrite<-Aqt;apply(Yf4c x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite<-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.


Theorem Yf4v {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->Yf4t initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial YKD u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKD,u)=(r,v) ->YXH r ->
Yf4h owns bs ts arr o b key src(Yl u) ->YPS owns bs ts arr o b(Yl v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(Yf4u initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qb8t.

Module Qb8u.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw Qb8o Qb8q Qb8r Qb8s Qb8p QawP QawM Q3f QWv Qvy Quz QfF QbD QawK QawJ QF2.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qb8t QawL QaEo Qbo Qah QawI.
Import Permutation.

Example new_keeps_records:
keeps_key(strlit "ts")YeyJ(Yh guestFn_htab_new)=true/\
keeps_key(strlit "bs")Ydj(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yf4w {F}(s:state 64 F)hp owns bs ts arr old others:
Yhz s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybl s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> &_).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base&_&Wide&Cont).
destruct(Yha s hp _ _ _ _ Cont Base Wide(Yx rb)88 ltac:(left;auto))as(_&_&Up);lia.
Qed.

 
Theorem alloc_step {F}(s t:state 64 F)hp owns bs ts arr old others:
mapped s ->Yhz s hp owns bs ts arr old others ->evaluate(YVB,s)=(None,t) ->
exists top dst,w2n hp+88<=w2n top/\Yhz t top owns bs ts arr old(dst::others) /\
FLOOKUP(locals t)(strlit "binner")=Some(ValWord(Yx dst)) /\Yx dst=hp/\Yau dst=32/\
YaB t top dst/\(forall r,List.In r(old++others) ->Yx r<>hp) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Run.
pose proof(Yf4w s hp owns bs ts arr old others T)as Base.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
set(owns':=fun b n=>owns b n \/YB2 bs arr b n).
assert(Grp':YcY s hp owns'(old++others))by exact(proj2(YeyF s hp owns(YB2 bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)
by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold Yc6;lia]).
destruct(YeIb s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)
as(top&dst&Ht&At&Range&Hw&Adr&Bd&Sd&Rd&Ne&Grp2).
destruct(Yc1 s t(Some(strlit "binner"))_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeIS _ _ _ _ _ _ D Lookup)as(-> &_).
set(en:=set_locals ls(dec_clock s))in*.
assert(Men:mapped en)by exact M.
assert(Hen:Yo en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Ybn8 en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(Yl t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(Yl t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(Yap _ _(proj1 block_pointer_after_init)(Yh guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(Yap _ _(proj1 union_keeps_records)(Yh guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yj;apply Below.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(YeyF t top owns(YB2 bs arr)_)Grp2)as(G1&G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YeyL s t bs _ old old);[|exact Bind|apply YeyM].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(YeyD spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(YCe spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B&W&Wide&Cont).
apply(Ysf s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(Yha s hp _ _ _ _ Cont B Wide b n Seg)as(_&_&Up).
unfold YB in Cw;lia. }
split.
{ apply(YeZ5 t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite<-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r&Ar&Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite<-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Q7Q QJC Qb0K QCS QawU Qcp QdA QoX Qbj QBI QfL Qmn Qbf QawH Ql2 Qb2.
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Example set_keeps_records:
keeps_key(strlit "ts")YeyJ set_body=true/\keeps_key(strlit "bs")Ydj set_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma nodup_app_apart {A B}(f:A->B)l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.

Lemma Yf4x {F}(x y:state 64 F)tab bits P:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yhc x tab bits P ->Yhc y tab bits P.
Proof.
intros D Mm(nodes&next&N&X&A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold Yfq in*;rewrite<-Mm;assumption.
Qed.

 
Theorem Yf4y {F}(w en fin:state 64 F)top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):
mapped en ->Yl en=Yl w ->
Yhz w top owns bs ts arr(pre++rb::post)others ->
YCB w rb ->Yhc w(Yx rb)(n2w 20*n2w 8)%w Q ->Q value ->Yau rb=20 ->
List.In qt others ->Yau qt=20 ->YhY w(Yx qt)key ->
Ya en(strlit "t")(Yx rb) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->
exists stop new,w2n top<=w2n stop/\Yhz fin stop owns bs ts arr(pre++YdA rb new::post)others/\
YCB fin(YdA rb new) /\Yhc fin(Yx rb)(n2w 20*n2w 8)%w Q/\
(forall b n x,YmT owns(pre++post++others)b n ->YB b n x ->memory fin x=memory w x) /\
memaddrs fin=memaddrs w/\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Tp&OB&OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:Yo en top)by(change(Yo(Yl en)top);rewrite Fen;exact H).
assert(ReadyRb:YaB en top rb).
{ change(YaB(Yl en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcY en top owns(rb::rows)).
{ apply(YU9 w en top owns _ Fen);exact(YeZ5 w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->Yav(YB2 bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yx rb<>Yx q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,YB2 bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold Yc6;lia. }
assert(Rqt:Ybe w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(YeIP w top qt key Rqt Key)as(Fit&Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,Ycy key(Yau rb)cell ->exists b n,YmT owns rows b n/\YB b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b&n&Seg&Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(YeyG en fin top owns(YB2 bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query
ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)
as(stop&new&Hf&Af&Range&_&Rd2&Grp2&Gap2&Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YmT owns rows b n ->YB b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
 
assert(Trunc:YaP en top rb).
{ apply(YhG w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_&_&_&_&_&_&_&_&Shape);rewrite<-Brb.
destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];destruct Lay as(_&_&_&_&S&_);exact S. }
assert(RQ:YoP(Yx rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb))
(array_order(table_arrays_at rb))(YcZ(table_arrays_at rb))(Qas.table_stride rb)key 20).
{ apply Yblh;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b&n&Seg&Cw).
destruct Rqt as(B&_&Wide&Rc).
destruct(YcA w top _ _ _ _ Rc B Wide b n Seg)as(_&_&Up);unfold YB in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b&n&Seg& (Lo&Up)).
assert(Ne:Yx rb<>Yx qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold Yblf,YvA in Reg.
destruct Reg as[R|[R|[R|R]]];apply R;
[destruct(Ap b n(Yx rb)88 Seg ltac:(left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:Yhc en(Yx rb)(n2w(Yau rb)*n2w 8)%w Q)
by(rewrite Brb;exact(Yf4x w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(YeKZ en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ)M Ht Hk Hv Qv OwnE Run)as(TR&Own2).
assert(LinkedT:YCB fin(YdA rb new)).
{ destruct TR as[(Rr&L)|(nodes&order&stop' &_&_& (Rr&L))];
[rewrite(Yedv fin stop top(YdA rb new)rb Rd2 Rr eq_refl);exact L|
rewrite(Yedv fin stop stop'(YdA rb new)_ Rd2 Rr eq_refl);exact L]. }
 
assert(Slot:forall base len off',owns base len ->off'+8<=len ->Yj fin base off'=Yj w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yj;apply(Keep base len);[left;exact O|].
unfold YB;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(Yap _ _(proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(Yap _ _(proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++YdA rb new::post).
assert(InEq2:forall x,List.In x(YdA rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite<-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YeyL w fin bs _(pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(YeyD spec I))].
- unfold old';apply List.Forall2_app;[apply YeyM|constructor;[repeat split|apply YeyM]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(YCe spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[|exact Rd2|].
all:apply(Ysf w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeZ5 fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Qaxk.
Example htab_set_decl:FLOOKUP Yi(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Yf4z {F}(x:state 64 F)body ls rt:
code x=Yi ->
QJ.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->
body=set_body/\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\
FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\
FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_;_] [_;_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(Ye9 a(eq_sym H))as[tw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(Ye9 k(eq_sym H))as[kw ->]end.
match goal with H:snd(_,One)=shape_of c|- _=>destruct(Ye9 c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.

Lemma Yf50 {F}(x y:state 64 F)h owns bs ts arr old others:
Yl x=Yl y ->Yhz x h owns bs ts arr old others ->Yhz y h owns bs ts arr old others.
Proof.
intros E(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&Rest).
destruct(Yf4k x y E)as(Dm&Mm).
split;[change(Yo(Yl y)h);rewrite<-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(Yl y))(strlit "bs")=Some(ValWord bs));rewrite<-E;exact Bs.
- change(FLOOKUP(globals(Yl y))(strlit "ts")=Some(ValWord ts));rewrite<-E;exact Ts.
- apply(List.Forall2_impl(R1:=YaR x bs));[|exact Bind].
intros spec r(Sl&Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q&Iq&Sl&Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(YU9 x y h owns _(eq_sym E)Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.

Lemma Yf51 {F}(s t:state 64 F)d f args r:
evaluate(Call(Some(d,None))f args,s)=(r,t) ->YXH r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as<- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];
try solve[injection E as<- <-;first[exact(False_ind _ N)|reflexivity]];
destruct d as[[[]k]|];
repeat match type of E with context[if ?c then _ else _]=>destruct c end;
injection E as<- <-;first[exact(False_ind _ N)|reflexivity].
Qed.

Lemma Yf52 {A B}(f:A->B)pre x post rest r:
List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite<-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.

Example miss_names:Ybly=Seq YVB YeIU.
Proof. reflexivity. Qed.

Import Qkj.
Theorem miss_arm {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->Yf4t initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(YP _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb8r.one_nonzero X)|reflexivity]).
unfold YYi in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YOM Ybly Ybm0,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YVB,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf51 u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf51 w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YOM Ybly Ybm0)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Ybly u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Ybly Ybm0 u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YVB u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeIU w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial Yblz w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(Yf4k x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf50 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcA x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YB in Cw;lia. }
destruct(Y0C x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybe x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YQ _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeIU in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(Yf4z w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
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
set(P:=fun v=>YHY x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YHY w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhc w1(Yx rb)(n2w 20*n2w 8)%w Q).
{ apply(YUR w1 _ _ P Q);[|apply(Y5I x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysf x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YhY w1(Yx qt)key)by(apply(YeIR x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCB w1 rb)by exact(YXz x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf4y w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
 
set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yi)by exact(YP _ _(proj1 M)_ _ Runion).
unfold Yblz in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(Yf4o w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in*.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YPS owns bs ts arr o b(Yl fu) /\Yb8 owns(Yl u2)(Yl fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++YdA rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaB fs stop dst).
{ apply(Ysf w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Yf4Q initial fs eu fu fu stop owns bs ts arr old' []dst others qs rv2 M Ren eq_refl eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)
as(h3&a3&G3&T3&Ready3&Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->YZ q c n ->YB c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(YdA rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_&_&_&_&_&_&_&ReadyOld2&_).
assert(Rrb2:YaB fs stop(YdA rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,YZ(YdA rb new)c n ->YB c n a ->memory fu a=memory fs a)
by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL&_&BU).
pose proof(Bounds ts 72 OT)as(TL&_&TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_&_&HiB);unfold YB in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(YdA dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(Yf4s fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(Yf4s w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold Yj;rewrite K1;[exact Cb|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(Yf4s fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(Yf4s w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold Yj;rewrite K1;[exact Co|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q&Iq&Aq&Bq) &Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(YUR fu _ _ Q).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+exists(YdA dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysf fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
*apply(Ysf w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
*intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite<-Arb;change(Yhc fu(Yx(YdA rb new))(n2w 20*n2w 8)%w Q).
exact(Y5I fs fu stop(YdA rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_&_&_&_&_&_&_&_&Grp3&_).
rewrite<-Aqt;apply(Yf4c x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf52 Yx pre(YdA rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(YXz fs fu stop(YdA rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf52 Yx pre(YdA rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qb8u.

Module Qb8v.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw Qb8o Qb8q Qb8r Qb8s Qb8p QawP QawM Q3f QWv Qvy Quz QfF QbD QawK QawJ QF2.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qb8t Qb8u Qmn QoX QbC.

Lemma load_word {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as<-;exists w;reflexivity.
Qed.

 
Definition storage_seed {F}(y:state 64 F)owns bs ts arr:=
forall h old others bw ow,Yhz y h owns bs ts arr old others ->
Yj y bs 32=panSem.Word bw ->Yj y ts 32=panSem.Word ow ->
exists Src:word 64->Prop,(forall v,Src v ->Y06 others v/\v<>ow) /\
Yhc y bw(n2w 20*n2w 8)%w(fun v=>YHY y h others v/\~Src v/\v<>ow) /\
Y7n y ow Src/\(forall r,List.In r old ->Yx r=bw ->YCB y r).
End Qb8v.

Module Qb8w.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw Qb8o Qb8q Qb8r Qb8s Qb8p QawP QawM Q3f QWv Qvy Quz QfF QbD QawK QawJ QF2.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qb8t Qb8u Qmn QoX QbC.

Import Qb8v.

Theorem Yf53 {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(YAc off)s ->
List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
Yhz s hp owns bs ts arr old others ->evaluate(YAc off,s)=(None,t) ->
exists h pre dst post a,old=pre++dst::post/\Yan s bs off(Yx dst) /\w2n hp<=w2n h/\
Yhz t h owns bs ts arr(pre++YdA dst a::post)others/\
(forall b n x,YmT owns(pre++post++others)b n ->YB b n x ->memory t x=memory s x) /\
memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Run.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ybl s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(YcPY s t off bs ts(Yx src)(Yx dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en&fin&ret&Edge&Dst&Src&Fen&Eu&Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcY en hp owns(dst::rows)).
{ apply(YU9 s en hp owns _ Fen);exact(YeZ5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yav(YB2 bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
assert(GB:forall b n,YB2 bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc6;lia. }
destruct(YeyH initial en fin hp owns(YB2 bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,YmT owns rows b n ->YB b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo&_&Up).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YP _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yap _ _(proj1 union_keeps_records)(union_body,en)(YP _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++YdA dst a::post).
assert(InEq2:forall x,List.In x(YdA dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YeyL s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YeyD spec I)].
- unfold old';apply List.Forall2_app;[apply YeyM|constructor;[repeat split|apply YeyM]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yj in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YCe spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(YaB(Yl t)h(YdA dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:YaB s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(YfF s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeZ5 t h owns _ _ InEq2);exact(YU9 fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Lemma Yf54 {F}(s:state 64 F)b off v v':Yan s b off v ->Yan s b off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma Yf55 {F}(s:state 64 F)base specs items sp:
List.Forall2(YaR s base)specs items ->List.In sp specs ->exists r,List.In r items/\YaR s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q&Iq&Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.

Lemma Yf56 {F}(s:state 64 F)base specs items:
List.Forall2(YaR s base)specs items ->List.NoDup(map Yx items) ->
forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->
Yan s base(record_offset sp1)a1 ->Yan s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(Yf55 s base xs rs sp2 Rest I2)as(q&Iq& (Sq&_)).
pose proof(Yf54 s base _ _ _ S1(proj1 R))as X1;pose proof(Yf54 s base _ _ _ S2 Sq)as X2.
apply Nin;replace(Yx r)with(Yx q)by congruence;apply List.in_map;exact Iq.
- destruct(Yf55 s base xs rs sp1 Rest I1)as(q&Iq& (Sq&_)).
pose proof(Yf54 s base _ _ _ S2(proj1 R))as X1;pose proof(Yf54 s base _ _ _ S1 Sq)as X2.
apply Nin;replace(Yx r)with(Yx q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.

 
Definition YSn {F}(s:state 64 F)h(old others:list table_instance)(Src:word 64->Prop)bs ts bw ow:=
Yj s bs 32=panSem.Word bw/\Yj s ts 32=panSem.Word ow/\
(forall v,Src v ->Y06 others v/\v<>ow) /\
Yhc s bw(n2w 20*n2w 8)%w(fun v=>YHY s h others v/\~Src v/\v<>ow) /\
Y7n s ow Src/\(forall r,List.In r old ->Yx r=bw ->YCB s r).

 
Theorem Yf57 {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached QG.entry_call initial(YAc off)s ->
List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
Yhz s hp owns bs ts arr old others ->YSn s hp old others Src bs ts bw ow ->
evaluate(YAc off,s)=(None,t) ->
exists h old',w2n hp<=w2n h/\Yhz t h owns bs ts arr old' others/\YSn t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Run.
destruct(Yf53 initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yx old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf55 s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yx r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yx dst<>bw).
{ apply(Yf56 s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(Y0C s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YZ q c n ->YB c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdA dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf4s s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf4s s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YUR t _ _(fun v=>YHY s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ysf s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y5I s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf4c s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YXz s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YXz s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.

 






Import QawR QtN Qec Qej.

 
Lemma Yf58 {F}(s:state 64 F)hp r sources:
Ybe s hp r ->YUD s r sources ->
Y7n s(Yx r)(Yf1 sources).
Proof.
intros(Base&W&Wide&Rep)Values.
destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&Count&Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(Yfl(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(YbO(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.

 
End Qb8w.

Module Qb8x.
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
Import Qeb Qb8m Qb8D Qbd QY QT QU Qno Qb8n QFX QrX QQ Qbb Qac Qb9 Qoh Qb8A Qbj QaI QaR QN Qaq Qas Qb8w QaQ Qad Qbt QaW QeP Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem Yf59 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row name key:
Y7 s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
List.In(record_offset row) [8;24;40;56] ->Yo s hp0 ->Yf4L s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc0 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YWa off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybl s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya7 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOz _ _ ND))as Dist.
assert(Ne:Yx item<>Yx q).
{ rewrite map_app in Dist.
refine(Yf56 s tx _ _ Tx(proj2(YOz _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite<-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykj en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
Qed.

Theorem Yf5A {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 ret:
Y7 s bs tx msg fence first owns ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yo s hp0 ->Yf4L s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc0 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YWa off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybl s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya7 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOz _ _ ND))as Dist.
assert(Ne:Yx item<>Yx q).
{ apply(Yf2T old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykj en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell).
Qed.


Lemma Yf5B {F}(s:state 64 F)tx hp h off r old fresh warm owns:
List.Forall2(YaR s tx)tx_rows fresh ->
YcY s hp owns((old++fresh)++warm) ->
List.In off[16;32;48;64] ->Yj s tx off=Word(Yx r) ->YaP s h r ->
List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(YWa off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybl s tx tx_rows fresh spec Tx InSpec)as(pre&q&post&Parts& (Sq&_)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(Ya7 s hp h q r(proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.

 
Lemma Yf5C {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yf4L s u tx hp ->memaddrs u=memaddrs s ->be u=be s ->
(forall off,List.In off[16;32;48;64] ->Yj u tx off=Yj s tx off) ->
Yam u bs pl rows n bo arr tx log builder msg fence first ->
Yo u stop ->Yf4L u t tx stop ->Yf4L s t tx hp.
Proof.
intros Past D B Slots(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(Yc0 u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(Yep s u hp r Tr D B Keep)as Mid.
assert(Su:Yj u tx off=Word(Yx r))by(now rewrite Slots).
pose proof(Yf5B u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su(conj(proj1(proj1 G r Im))(proj2 Mid))b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.

Lemma Yf5D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yf4L s t tx hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(Yc0 s hp h Ptr H)as Eq;subst h.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
pose proof(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply Keep;lia.
Qed.
End Qb8x.

Module Qb8y.
Import Qb83.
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
Import Qb8l Qb8x QvS Qb8m QbR Qar QY QrX QOX QrP QZ QaC QkU QQ Qvw QmF QN Qaq QfP Qad Qee Qae QaA Qd5 QAZ Qas QaI QLV Qbj QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yf5E {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64)L(r:table_instance):=
(exists hp old fresh warm,Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
Yue s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)).
Definition Yf5F {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64)L(a:word 64):=
YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/YB log YJ a \/
exists r b len,Yf5E s bs pl rows n bo arr tx log builder msg fence first L r/\YZ r b len/\YB b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yz.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yf5F s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma Yf5G r b len a:Yf5E s bs pl rows n bo arr tx log builder msg fence first L r ->YZ r b len ->YB b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Yf5H:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Yue t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Yc0 s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Ygl t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(Yf5G r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:YcY t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(Yf5G r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc0 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yx7 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yx7 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yx7 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.

Definition Yf5I:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;
Yag false;journal_key;strlit "journal";strlit "journal_cap"].

 
Theorem Yf5J {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp top:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->G s ->R s ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k Yf5I ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,YgS pl bo a ->memory t a=memory s a) ->
(forall a,Yf5F s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) ->
((forall a,Yf27 head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M(Pair& (Warm&Fields) &Early)Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+refine(Yf4J s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia)ltac:(lia)Slab _).
*apply Names;cbn;tauto.
*intros[];apply Names;cbn;tauto.
*intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+pose proof(w2n_lt hp);split.
*split.
-- apply(Yrj s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(YhD s t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by lia;lia.
*intros a E;rewrite<-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a(or_intror New)(proj1 New))].
- destruct(Yf5H s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al
Span D B Keep BG TG RM Ext)as((ht&old' &fresh' &warm' &New) &Et).
pose proof(Yc0 t top ht Pt(proj1 New))as E;subst ht.
refine(Yf4M s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L
Rows Lay New(proj1 Span)After D B _ _ _ Et _ _).
+intros k I;apply Names;cbn in I|-*;tauto.
+intros a C;apply Keep;right;now left.
+intros a C;apply Keep;right;right;right;now left.
+intros off r I Slot Tr b len a Seg C.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qb8y.

Module Qb8z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb0F Qb0G FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qe8.
Local Opaque Yi guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).




Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
 
Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=
forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->YN site0 g a0 ->QJ.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).


Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 


 


 


Theorem reader_invocation root(start:state 64 F)site f args:mapped start ->arithmetic_reader 8 f=true ->YcE root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz&Gz&Dz&Bz&_).
apply(Yedf bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold Yy;rewrite Mz,Gz;reflexivity.
Qed.


 


Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;
repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.


 










 


End GetAccount.
End Qb8z.

Module Qb90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qe8 Qb8z Qb0F Qb0G.
Local Opaque Yi guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 


 
Definition copy_entry(e:state 64 F):=exists dst size,Ya e(strlit "dst")dst/\Ya e(strlit "n")(n2w size) /\
size+32<dimword 64/\w2n dst+size<=dimword 64/\
forall a,Yec5 e bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n dst \/w2n dst+size<=w2n a.
 


 


End SetCode.
End Qb90.

Module Qb91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QtB QDT Qbq Qay Qe8.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 


End Destroy.
End Qb91.

Module Qb92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 






 


 


 


End DestroyStorage.
End Qb92.

Module Qb93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 
Definition Yf5K(e:state 64 F):=exists addr,Ya e(strlit "t")address/\Ya e(strlit "key")addr/\
(forall hp outer rws,YmG e tx hp log kbuf outer rws ->
w2n tx+72<=w2n(Yx outer) /\YAk(Yh guestFn_jdel)e log).








End DestroyStorage3.
End Qb93.

Module Qb94.
Import Base.
Import words alignment.
Import panSem.
Import Qd5 QaA Qbs Qaz Ql2 Q1O Qa5 Qad Qas.
Open Scope N_scope.

Theorem Yf5L {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->Yau r<=64 ->
let a:=table_arrays_at r in
YoP(Yx r)hp(array_keys a)(array_nodes a)(array_order a)
(YcZ a)(table_stride r)(YE bs)(Yau r).
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_&Bounds)Member Width.
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(YE bs)64).
{ left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity. }
apply(YeeG hp r(YE bs)8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k(-> & ->)Seg;exact(proj2(proj1 Group r Member)_ _ c k Buf Seg).
Qed.
End Qb94.

Module Qb95.
Import Base.
Import words.
Import panSem.
Import QOX QFX QAZ QaI Qd5 QaA Qaq Qas Qad Qbs Qaz Qw2 QzD Qcp QY QaH Qdj.
Open Scope N_scope.

Theorem Yf5M {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->
Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp&old&fresh&warm&Layout)BsBuf Log Tx Fp.
change(Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YB in*;try lia.
assert(Away:YU buf 64 b len);[|unfold YU in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yx r) /\YaP s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import string.
Import mlstring.
Import Qb90 QU QT.




Import finite_map.
Import panProps.
Import Ast.
Import QN QaC Qxw QdI Qae QQ.
End Qb95.

Module Qb96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb93 Qb94 Qb95 Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI.
Local Opaque Yi guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
 


 


Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
 




 






End DestroyStorage4.
End Qb96.

Module Qb97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb93 Qb94 Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI Qb96 Qb0J Qb95.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
Lemma marks_frame {F}(x y:state 64 F)tx:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yedl x tx ->Yedl y tx.
Proof.
intros Mm Gg Dd Bb Mr h H;unfold Yo in H;rewrite Gg in H;destruct(Mr h H)as(r&S&Tr);exists r;split.
- unfold Yj in*;rewrite Mm;exact S.
- exact(YhG x y h r Mm Dd Bb Tr).
Qed.
 


 


 


Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedl x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.


 




End MarksPaths.
End Qb97.

Module Qb98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb93 Qb94 Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI Qb96 Qb97 Qb0J Qb95 QOQ Qan8 QaB Qhw Qah Qm6.
Local Opaque Yi guestAst evaluate.


Definition Yf5N:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].


Definition Yf5O:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent Ynw.


Local Opaque Ynw.


 


Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedl x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.




 


End GetStorage2.
End Qb98.

Module Qb99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO QkU QED Qjh Qzu Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN Qw2 QtN Qac Qd5 Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QgO QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp.

Import QaW Qbb QaH QeP QjI Qth QFX QAZ QsF QKv Qkk QaO QK4 QFp QHU QpK Qpq QlP QoX QOH QMz QOc Qbt QOC QOW QLH QNw QJO QO2 QIE QzD QHZ QDy QCF QO7 QNN QPf QPm QHI QOx Ql2 QML QQm QOy QPg QH3 Qvz QOi QEE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QGX QazM QdP Qbg Qe2 Qbw QaU QQ QbX QkU QaC Qbp Qae Q5G Qaf ProtectedGlobal QrX.
Import Qb93 Qb94 Qb0I Qb92 Qb0H Qb8z Qb90 Qb0F Qb91 QQz QcR Qe8 QazO QazN QOX Qxw Qb0G QaxI Qb96 Qb98 Qly Qb97 Qb0J Qb95 QOQ Qan8 QaB Qhw Qah Qm6.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.




 


Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedm x bs tx msg.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.


End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedm x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.




 


End GetStorage3.
End Qb99.

Module Qb9A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QazO QazN QLV Qaq Qd5 Qbj Qcp QiH QrX QaI QkU QaC QQ QazP Qb0I QP5 QQm QOX Qxw Qas QajC QeP Qoh Qb0J Qly Qb99 Qaxp QcL QdA Qnw QOy.
Local Opaque Yi guestAst evaluate.
 


Lemma Yf5P {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:
Yo s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YZ r b len ->
88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:Ybe s hp r).
{ destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Yc0 s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_);exact(proj1(proj1 Gr' r I)).
- pose proof(Yc0 s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yc0 s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq&Wq&Wide&Rep);exact(YcA s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
 


 
End Qb9A.

Module Qb9B.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarh Qarg Qarl Q2b Qarm Qaqe Qarn Qaro QaeI Qeu QdT Qih QQ Qoh Qeq QcY Qdx QcU Qg1 QG Qac QbD QaO QlC QfW QbI Qva.
Local Abbreviation body:=Yco.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qarp Qjb Qh8.
Local Example suffix_keeps_nibble:keeps_key YaH YsP body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf5Q input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n YG<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n/\YB b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->
YEr s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdKS body s(YiB a(memory s a))Ye79 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(Ywc _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye79 in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye78 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yo9 YbjI body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ykj en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(Yfg _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye6r start s en z cap a lower val M Base Root U P(YZg _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye6q en z nib a val(YP _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye70 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye6o start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye6p start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qb9B.

Module Qb9C.
Import Qb83.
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
Import Q6O QvS Qb8y Qar Qcv QT Qah Qau QOX Qas Qb9A Qb8n Qan QrP QZ Qaj QaC QfQ QQ QcB Qab Qai Q2b Qao QJ Qcq Qaa QN Qaq QG Qaqe Qb9B Qarp QfP Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ye1X.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yco)
Yf5I=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yf5R {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:=
((b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YJ) \/
exists r,Yf5E s bs pl rows n bo arr tx log builder msg fence first L r/\YZ r b len) \/
(b=log/\len=w2n fence-w2n log) \/ (b=pl/\len=64) \/ (b=bo/\len=72).

Theorem Yf5S input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5R s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YEr s X ->evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
((forall a,Yf27 head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yho Yco s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k Yf5I ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YJ)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YB b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(Yf5J head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top
Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YB;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yf1p s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold YgS;cbn[List.In];tauto))as B.
rewrite Yq in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a[<-|[<-|[<-|[<-|[]]]]].
all:first[apply(W pl 64 _);[right;right;left;auto|unfold YB;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia]
|apply(W bo 72 _);[right;right;right;auto|unfold YB;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia]].
- intros a I.
assert(Fp:Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf4P s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YJ a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf5P s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.

Definition YIS(pl b:word 64) (len:N):=
b=n2w 88/\len=w2n pl-88.

Theorem Yf5T input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5R s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
FLOOKUP(globals head)YaH=Some(ValWord nib) ->
YEr s(YIS pl) ->
YEr s X ->evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
G t/\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(Yf5S input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next&Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_&_&Sfront&_&Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Low by lia;lia.
- pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
apply(Yf5Q input ctxt s0 k sys s t ret nib hp a lower(YIS pl)
Decl Sys At U Pair H Limit Nib Sfront(Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists(n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End Qb9C.

Module Qb9D.
Import Base Classical.
Import words.
Import Qb9C Qas Qaq.
Open Scope N_scope.

 
Lemma YAA(pl bs msg:word 64)item:
88<=w2n pl ->w2n pl<=w2n msg+176 ->
(forall c k,YZ item c k ->
(w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c) ->
Yav(YIS pl)item.
Proof.
intros Low High Loc b n c k[-> ->]In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qb9D.

Module Qb9E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait.
Theorem Yf5U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Ready:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YK2 en fin hp item key(n2w 1)rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qb9E.

Module QnT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QM8 QO4 QMe QaiZ Qcw QiL QaI Qbj Qb9E Qgr Qeb Qbo QgB QJ Qao Qaf QaB Qac QaQ QU Qae Qaa Qa0M QN QT Qaw QQ Qab.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=YmO(Yh guestFn_get_account_optional).

Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YZo s tx/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/
Y9z initial s tx key.

Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:
Yl t=Yl s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Y2f s t tx Eq Linked)(conj Lo Hi)).
- right;exact(YJY phase s t tx key Eq Heap).
Qed.

Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- destruct(Ydbn s t bs pl rows n bo arr tx log builder msg fence first key
Tables Linked Lo Hi Map Key Run)as(Next&Reads).
split;[exact Next|intros _;left;auto].
- destruct(YdcP phase s t bs pl rows n bo arr tx log builder msg fence first key
Tables Heap Map Key Run)as(Next&Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.

Definition YSj {F} root(start:state 64 F)a:Prop:=
forall s t value,reached root start after_block_read s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.

Theorem Yf5V {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start block_lookup_tail s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")target ->scratchStart<=w2n a ->
YSj root start a ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t target ret Visit(proj1 Ms)Key Run)
as[Same|(mark&marked&before&done_&value&AtMark&Entry&K&Mark&Next&_&AtWitness&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Yf5U mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(Yl before)a=memory mark a);rewrite Next;exact Keep.
Qed.

Lemma YDr {F}(s t:state 64 F)key:
Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->
Ya t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(Yc1 s t None _ _ Run)as(body&ls&rt&value&last&Entry&Eval&Exit&Bind).
unfold Ya;rewrite Bind;exact Addr.
Qed.

Theorem Yf5W {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n a ->YSj root start a ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail s t ret
eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Ydbu s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- rewrite<-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Ydbu mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Yf5V root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark(YDr mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite<-FirstMark;change(memory(Yl t)a=memory(Yl u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End QnT.

Module Qb9F.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc.
Open Scope N_scope.
Import QzW QHk QaR.

 
Theorem Yf5X {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop:
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
Ybe s hp r ->Ybe t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->
YnB base bytes(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB base bytes addr ->memory t addr=memory s addr) ->
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya7;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdFn s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept&W).
split;[|exact W];rewrite<-ListEq in Kept,Unique.
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.

Theorem Yf5Y {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop ns ord:
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
Ybe s hp r ->Ybe t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->
YnB base bytes(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r) ->YB base bytes addr ->memory t addr=memory s addr) ->
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya7;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdFp s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept&W).
split;[|exact W].
set(move:=YdFq r hp ns ord).
assert(Fixed:forall l,~List.In(Yx r)(map Yx l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YdFq;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yx r)(map Yx pre++map Yx post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YdFq;destruct(classical_dec _)as[_|D];congruence. }
rewrite<-Changed,!map_app in Kept;rewrite<-ListEq in Unique.
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YnA s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YdFs;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YdFs;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YdFs;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[rewrite<-!map_app,map_map;change(List.NoDup(map(fun q=>Yx(move q))((old++fresh)++warm)));replace(map(fun q=>Yx(move q))((old++fresh)++warm))with(map Yx((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YdFr);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End Qb9F.

Module Qb9G.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfB QfL QuD Qoh Qaid Qaih Qaic.
Open Scope N_scope.
Import Qaii Qb9F QaR.

 
Theorem Yf5Z {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
( (YaP t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
post stop target/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Ykj s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(Yqr t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(Yf5X s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(Yf5Y s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End Qb9G.

Module QR1.
Import Qno QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl QfZ Qgm QcF QiM.

Import Qsm QcW Qaam Qacu QhE Qun Qbz Qap QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU QZ QY Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2 QwP.
Import asm.
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw Qae QDq QRZ QS6 QgD QeP QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QfL QuD Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qaii Qcp.
Open Scope N_scope.
Import QO4 Qail QM8 Q25 Q9Q Qaij Qaii QSK Qgr QmS Qb9F Qb9G.

 

Lemma Yg7 {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros E G;apply(YiS s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.


Theorem Yf5a {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
post stop target/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Yf5Z s t bs tx msg fence first owns
o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.

Theorem Yf5b {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence firstmsg(owns:word 64->N->Prop)o row r hp key value ret:
Y7 s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdcD first s hp r key ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
YdcE first t stop target key/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Y7 t bs tx msg fence firstmsg owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(Yf5a s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret(fun stop target=>YdcE first t stop target key)Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(Ydc2 s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdCo s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YdcA s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.

Theorem Yf5c {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Layout&_).
destruct(YdGA s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep&Fit).
pose proof(YdCp s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YdGB s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(Yqr t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(Yf5X s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(Yf5Y s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.

Theorem Yf5d {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yan s tx(record_offset row)(Yx item) ->
Yo s hp ->YaP s hp item ->
YJF(Yx item)(array_order(table_arrays_at item))(YcZ(table_arrays_at item))key hp(Yau item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
R t/\ (exists stop target,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\Yx target=Yx item/\Yau target=Yau item/\YaP t stop target) /\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
destruct(Yf5c en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret
(Yg7 s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)
as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply Yg7;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(Yh3 fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem Yf5e {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yan s tx(record_offset row)(Yx item) ->
Yo s hp ->YaP s hp item ->
YdcD initial s hp item key ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
R t/\ (exists stop target,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YdcE initial t stop target key/\Yx target=Yx item/\Yau target=Yau item/\YaP t stop target) /\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:YdcD initial en hp item key)by(destruct initial;[exact Rel|exact(YdcN s en _ _ _ Entry Rel)]).
destruct(Yf5b initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret
(Yg7 s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply Yg7;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(YdcN fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(Yh3 fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem Yf5f {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZo s tx ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\YZo t tx.
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(Yf5d s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row
ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem Yf5g {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y9z initial s tx key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(if initial then Y9z false t tx key else YZo t tx).
Proof.
intros R Tables BsR TxR MsgR(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(Yf5e initial s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row
Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yan t tx 8(Yx target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.

Theorem Yf5h {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR[(A&Hi&Fit)|H]M Key Run.
- destruct(Yf5f s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Yf5g phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End QR1.

Module QsN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaB Qcw QT QU QOs QUm Qg6 QQ QnT QMe Qab Qgr QiL QJ Qac QaI QN QaQ QWF Qae.

Open Scope N_scope.

Definition YeS {F}(s:state 64 F)bs key:Prop:=
(YcG s bs/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/
YXn s bs key.

Local Lemma Yf5i {F}(s t:state 64 F)bs key:
Yl t=Yl s ->YeS s bs key ->YeS t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Ynh s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YDD s t bs key Frame Heap).
Qed.

Local Lemma Yf5j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeS s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->YeS t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y6q s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(YdcM s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.

Definition YGj {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=
forall en t value,reached root start after_block_read en ->R en ->
evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.

Theorem Yf5k {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start R ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Ycl s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(Yf5i s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(Ycl done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Witness before done_ ret AtWitness Tb Read)).
Qed.

Local Definition optional_tail:=YmO(Yh guestFn_get_account_optional).

Theorem Yf5l {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start R ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Yf5j s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Ycl u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Yf5j mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yf5i u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
exact(Ycl last t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Yf5k root start marked last key value bs pl rows n bo arr tx log
builder msg fence first Map AtBlock Rmark BlockZ
(YDr mark marked key AddrM MarkM)Witness Read)).
Qed.
End QsN.

Module QPD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.

Open Scope N_scope.

Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqn Ygf panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Yf5m input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yz) ->
(forall u v hp next,R u ->table_heap_frame u v hp next ->R v) ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Visit))as Ms.
rewrite YvS in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s(set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope Ygf b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqn Ygf panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qau.Yae _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.




Theorem Yf5n input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->w2n YG<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(Yf5m input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(Yel u v bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(Tables&Indexes&Floor&Links).
exact(Yr0 u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.

Import Qaq.

Theorem Yf5o input ctxt initial k root scope s t ret
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->w2n YG<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->
R last/\forall a,YB msg 176 a ->memory last a=memory en a) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
R t/\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u/\forall a,YB msg 176 a ->memory u a=memory s a).
refine(Yf5m input ctxt initial k root scope s t ret P D Root Visit
(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame(Ready&Old);split.
+exact(Yel u v bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)
(f_equal(@be 64 HostMemory)Frame)Ready).
+intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u(Ready&Old).
destruct(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next((Tables&Indexes&Floor&Links) &Old)Frame;split.
+exact(Yr0 u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+intros a Own.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&_&_&Msg&First&_).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Fit:w2n a+8<=w2n hp)by(unfold YB in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At(Ready&Old)Read.
destruct(Optional en last v At Ready Read)as(Next&Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End QPD.

Module Q47.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA Qas QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfL QuD QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import Qfk QaY QiB Qcw QzI Qdn QeK Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE QS6 QcN QzR Qbj Qa5 QuD QeP Q25 Q7w Qr2 QwP.

Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae Qno QOs QgD Qaij QSK.
Import panSem.
Import Qeb QaB Qcw QOs QUm Qg6 QnT QMe Qab Qgr QiL Qac QaI QaQ QWF Qno QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import QcW Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QSK Qgr QmS Qb9F Qb9G.
Open Scope N_scope.
Import QR1 QSK Qg6 QUm QsN QWF Qgr.

 
Theorem Yf5p {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:
Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdCm(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Y7 t bs tx msg fence first owns/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(Yf5c s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.

Theorem Yf5q {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)key ret:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YcG s bs ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t/\YcG t bs.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf5c en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaF item hp key(n2w 1)rv
(Yg7 s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(Yh3 s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)
as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Yg7;[exact Exit|exact Rt]|].
apply(Ynh fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep bs 80 _ BsR).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yx item));rewrite Entry;exact Slot.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem Yf5r {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)key ret:
let R:=fun u=>Y7 u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YXn s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables BsR TxR MsgR(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf5p en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaF item hp key(n2w 1)rv
(Yg7 s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply Yg7;[exact Exit|exact Rt].
Qed.

Lemma Yif {F}(s t:state 64 F)bs key:
Yl t=Yl s ->YeS s bs key ->YeS t bs key.
Proof.
intros Frame[(Linked&Lo&Hi)|Heap].
- left;exact(conj(Ynh s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YDD s t bs key Frame Heap).
Qed.

Lemma YZs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeS s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->YeS t bs key.
Proof.
intros Tables[(Linked&Lo&Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y6q s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(YdcM s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.

 
Theorem Yf5s {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start(fun u=>RM u/\RO u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycl s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(Yg7 s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(Yg7 s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked/\RO marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf5q mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yf5r mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz&TzO).
pose proof(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(Yg7 marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd&WdO).
exact(conj(Ycl done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(Yg7 done_ t _ _ _ _ _ _ Exit WdO)).
Qed.

Local Definition optional_tail:=YmO(Yh guestFn_get_account_optional).
 
Theorem Yf5t {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start(fun u=>RM u/\RO u) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf5h true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycl u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(Yg7 u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yg7 u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf5h false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yf5s root start marked last key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ
(YDr mark marked key AddrM MarkM)Witness Read)as(Lm&Lo).
exact(conj(Ycl last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(Yg7 last t _ _ _ _ _ _ Exit Lo)).
Qed.
End Q47.

Module QwZ.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam Qaq.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ Qe6 QkQ Qs3 Qup QCK QC4 Qaa Qav Qbz QcA QgM Qaj Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QbG QbZ QaF QcF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfL.

Import QJ QG QbQ QcC QeT Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl QvH Qlt Qfj Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QeK Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE QS6 QcN QzR Qbj Qa5 QuD QeP Q25 Q7w Qr2 QwP.

Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae Qno QOs QgD Qaij QSK.
Import panSem.
Import QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QR1 QSK Qg6 QUm QsN QWF Qgr.
Open Scope N_scope.
Import Qbj Qbp QPD Q47 QR1.

Lemma Yf5u {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;lia.
Qed.
Lemma Yti {F}(s t:state 64 F)bs tx msg fence first owns hp stop:
Y7 s bs tx msg fence first owns ->table_heap_frame s t hp stop ->Y7 t bs tx msg fence first owns.
Proof. intros G[H E A Span B T D By W];exact(Yf5u s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.

 
End QwZ.

Module Qb9H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qoh QaA.
Theorem Yf5v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykj en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(Yfg _ _)Apart b len Own)Cell).
Qed.
End Qb9H.

Module QVn.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import words.
Import panLang.
Import SourceSemantics.
Import QQl Qcw QT Qah QaT Qa9 Qj0 Qbk QcB Qdv Qaf QJ Qjb QN QG Qnd Qh8 QVR QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ Qe6 QkQ Qs3 Qup QCK QC4 Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy.

Import QG QbQ QcC QeT Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qfl QvH Qlt Qfj Qah Qve Qfk QaY QiB QzI Qdn QeK Qgb Qbf Qam Q0d QLu Qbg Qag Qaf QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k Q8e QAI QbM QlN QaAE QS6 QcN QzR QuD QeP Q25 Q7w.



Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QhN QfK QfB Qmj Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qak Qd2 Qah QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 QaN Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi QaS Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.
Open Scope N_scope.
Import QbT QMI QMy QOd QQl QwZ Q47.

Lemma Yf5w {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len P88 Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.

 
Lemma Yf5x input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YGj(Yh guestFn_get_account)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yf5w en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End QVn.

Module Qb9I.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEv Qc6 Qgj Qve QaMo Qa7 Qbi QaMl Qva QaMs QiW QaMm QcB Qgg Qf7 Qcw QaEu QaO Qu9 QfW QaqX Qad Qai QaYV QC3 QxK Qae.
Local Opaque guestAst Yi evaluate.
Theorem Yf5y input ctxt s0 k en st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaI en ->reached YaI en after_block_read st ->
scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yz ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Sub))as C.
apply(YjQ st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcwT in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(Yn _ _ _ _ _ _ Sub At)as Visit.
+refine(YbpM start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(YiB addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcOw start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YG5 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Ywc _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycwu start st u base lower M Base U Saved(Yn _ _ _ _ _ _ Root Sub)Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcOJ(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(Ye0X st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcOI(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOT start u field_state YvO xs _ ls rt i e val(proj1 M)
(YZg input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ymt in*;rewrite(YcOL start u t YvO xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yak YaH Yqs(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Ycwz st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qb9I.

Module Qb9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qnw.
Theorem Yf5z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k YwR ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,Yo t stop/\w2n stop<=w2n Yz.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YoS en fin hp rv Me Ptr Al Lim Body)as(Gl&stop&Hp&_&_&Fit).
split.
- intros k In;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End Qb9J.

Module Qb9K.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw.
Local Opaque guestAst Yi evaluate.
Import QZA.
Theorem Yf60 {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->
Yam st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Key Run)
as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycl st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yl m));rewrite Entry;exact Ms).
pose proof(Yf5U m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf5z m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yo before h)by(change(Yo(Yl before)h);rewrite Next;exact H).
assert(G:forall k,List.In k YwR ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(Yn _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Ycwx input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaO _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold YwR;cbn[List.map List.In];tauto]).
pose proof(Ye0Z input ctxt s0 k before done_ rv nib addr h sp lower D(Yn _ _ _ _ _ _ Root AtW)Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yz)with scratchStart in Lim;lia)Read)as W.
change(memory(Yl last)addr=memory(Yl st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yl before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qb9K.

Module Qb9L.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YZo s tx/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/Y9z initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y2f s t tx E A)(conj Hi Fit))|right;exact(YJY phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(Ydbn s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(YdcP phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import QZA Qb9K.
Theorem Yf61 {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en(YmO(Yh guestFn_get_account_optional))after ->
Yam mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->Ya mark(strlit "addr")target ->evaluate(YdX 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Ydbu mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddh mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YwR)by(unfold YwR;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Ydbu m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddh m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yf60 input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qb9L.
