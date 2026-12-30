From Candidate Require Import ProofBatch0095 ProofBatch0083 ProofBatch0006 ProofBatch0002 ProofBatch0007 ProofBatch0081 ProofBatch0085 ProofBatch0084 ProofBatch0066 ProofBatch0004 ProofBatch0032 ProofBatch0082 ProofBatch0000 ProofBatch0040 ProofBatch0086 ProofBatch0107 ProofBatch0100 ProofBatch0034 ProofBatch0014 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0062 ProofBatch0059 ProofBatch0080 ProofBatch0090 ProofBatch0054 ProofBatch0058 ProofBatch0047 ProofBatch0038 ProofBatch0064 ProofBatch0023 ProofBatch0026 ProofBatch0041 ProofBatch0060 ProofBatch0012 ProofBatch0011 ProofBatch0003 ProofBatch0021 ProofBatch0067 ProofBatch0057 ProofBatch0093 ProofBatch0096 ProofBatch0102 ProofBatch0101 ProofBatch0001 ProofBatch0013 ProofBatch0106 ProofBatch0092 ProofBatch0071 ProofBatch0018 ProofBatch0022 ProofBatch0075 ProofBatch0077 ProofBatch0103 ProofBatch0097 ProofBatch0045 ProofBatch0043 ProofBatch0010 ProofBatch0061 ProofBatch0091 ProofBatch0098 ProofBatch0044 ProofBatch0105 ProofBatch0036 ProofBatch0063 ProofBatch0009 ProofBatch0035 ProofBatch0078 ProofBatch0099 ProofBatch0056 ProofBatch0046 ProofBatch0070 ProofBatch0089 ProofBatch0072 ProofBatch0094 ProofBatch0065 ProofBatch0037 ProofBatch0076 ProofBatch0073 ProofBatch0019 ProofBatch0005 ProofBatch0088 ProofBatch0028 ProofBatch0074.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
Module Qbuy.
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
Import QCu QO6 QY QZ Qap QfQ QFy Qqv QbO Qbk QiJ QaS QeN Qkk QN Qaq QPS QoS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem YhFM {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first(sp:word 64):nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->memaddrs z=memaddrs en ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) ->
(forall low,YaJ low(globals en) ->YaJ low(globals z)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->YrT en z bs tx msg fence first ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz&Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YB b len a ->memory z a=memory en a)by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YBU en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YeM en ev rec Act))).
- destruct(YlG _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YeM en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YRg en ev rec tail Px)as(hp&Hp).
split.
- apply(Yfa7 en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+exact Grow.
+intros a A;destruct(YyH en ev rec hp a(YeM en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YJH en ev rec hp a(YeM en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YBY en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj Ob Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qbuy.
Module Qbuz.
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
Import Qjt Qbuv Qbux Qee Qbuy QT Qan QaJ Qqv QQ Qa6 Qab Qai Qao QJ Qac QN QdC SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFN input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f YhFK ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(YhFL input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base&cap&sp&_&_&Sp&Le&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Hit)(Yac _ _ _ _ At))as Mx.
destruct(YhFH x z f args body ls rt v sp Mx Name En Call Sp)as(Keys&Grow).
exact(YhFM x z o root stack ev rec tail l bs tx msg fence first rec(proj1 Bo)J(proj1(evaluate_invariants _ _ _ _ Call))Keys Grow(N.le_refl _)
(fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qbuz.
Module Qbv0.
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
Import Qjt Qbur Qbus Qbut Qbuu Qbuz Qbux Qb83 Qee QHf Qyq Qty Qar QT Qkd Qan QaJ QaF QbK Qqv QQ Qa6 Qab Qai Qao QJ QaV Qac QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFO input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->Yad s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(YA,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhFC main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaO _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(YhFB input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(Yad(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhFD h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(Yjq s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhFN input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbux.YhFK map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhFA s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qbv0.
Module Qbv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAu QbWZ Qmd Qnq QY QT Qag QbAw QbAv Qax Qcc QZ Qap QfQ QaF QV7 QQ Qzg Qs5 Qab QfE Qf7 Qaf Qao QJ QaS QN QbA2 QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Opaque evaluate Yh guestAst.
Theorem YhFP input ctxt s0 k en t ev rec hp rv(P:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yo en hp ->w2n hp<=w2n Yz ->Ycu en ev rec ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(ev+n2w 88)%w ->YiY en ev P ->
(forall a,Yed en ev a ->P a \/scratchStart<=w2n a) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Ycu t ev rec/\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFn en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(Yns en t ev rec Pk(Yz6 en t Me(YQ _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbAw.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ynf emitter en(w2n hp)(proj1 Me)NoReset YfFl Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbAw.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbAw.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:YN ProofBatch0082.QbAw.log_site(strlit "log_append")ProofBatch0082.QbAw.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfFm input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:YiY x ev P).
{ pose proof Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Yfg,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)by(intros p I;specialize(Range p I);lia).
destruct(Yf9y(set_locals ls(dec_clock x))z ev entry h v P Mx Fr Ptr(proj2 Bound)Band P88 Px Name Log Ex)as(_&K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(YZl input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p[->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:Ycu x ev rec).
{ apply(Yns en x ev rec Pk(Yz6 en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(YfAP(set_locals ls(dec_clock x))z ev rec entry h v Active Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
apply(Yns z t ev rec Pz(Yz6 z t(YQ _ _ _ _ Ex Mx)(YQ _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
Qed.
End Qbv1.
Module Qbv2.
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
Import Base Classical.
Import QbWX Qbv1 QO6 QY QT Qa2 QDA Qfa QZ QfQ Qqv Q54 QbCv QQ QbO Qzg Qs5 Qab QJ QaS QeN Qkk QaR QN QG QPS Qae QoS Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem YhFQ input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
(forall hp owns,Y7 s bs tx msg fence first owns ->Yo s hp ->YfQy s s ev hp bs tx msg owns tail) ->evaluate(Yi guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N((Sx&Px&Plx&L88) & (owns&Ren&Res) &Obs)Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor&_&_&_&Hc&Ac&Lim&_).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcE s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act&Tl&Asep).
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
change(w2n Yz)with scratchStart in Lim.
pose proof(YfQz s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=YfR0 s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off&O& ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y5m s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:YiY s ev P)by exact(YfR1 s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yz)in Lim.
assert(Owned:forall a,Yed s ev a ->P a \/scratchStart<=w2n a).
{ intros a[(tb&T&Del)|(ld&L&i&I& ->)].
- rewrite P136 in T;injection T as<-;left;left;exact Del.
- destruct Own as(ld' &data&n&cap&Slot&Vec&Low&Gap' &_).
rewrite L in Slot;injection Slot as<-;right;rewrite Yq by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(YhFP input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe(proj1(proj1 Sx))Hc Lim Act Band P88 Hbig Owned Run)as(Final&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name YfQv ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key(preserves_key key 12)(Yi guestFn_emit_transfer_log))YfQv=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(YbI _ _(Ybx name 12)_(Ok name I)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
destruct(YgOd s t _ cursor rv(or_introl eq_refl)M Hc Ac Lim Run)as(stop&Hst&Ast&Lo1&Hi1).
assert(Grow:forall low,YaJ low(globals s) ->YaJ low(globals t)).
{ intros low(h&Hh&L1&U1);exists stop;split;[exact Hst|unfold Yo in Hc;rewrite Hc in Hh;injection Hh as<-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yj s pp 136=panSem.Word tp ->memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as<-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(YlG _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeM s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(YfQu s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(Yns s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(YlG _ _ _ _ _ N pp q I)as(Above&Frq).
destruct(YRg s ev rec tail Px)as(hps&Hps).
pose proof(YeM s pp q(Tl pp q I))as(tq0&ok0&on0&oo0&oc0&sz0&st0&Q0&_&Oq0&_&Rq0&_).
pose proof Oq0 as(Q01&Q02&Q03&Q04&Q05).
pose proof Hps as Hq;unfold Yo in Hq,Hc;rewrite Hc in Hq;injection Hq as<-.
destruct(YyH s pp q cursor a(YeM s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+destruct(YJH s pp q cursor a(YeM s pp q(Tl pp q I))Frq Hps A X)as(b&len&Rs&Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+apply Kev;lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yj s ev 136=panSem.Word tb)by(unfold Yj in*;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as<-.
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I0;unfold Yj;apply Keep;left;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YfAO s t tab sd a Hdr).
assert(T8:Yj s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(YeM s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136&Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YBY s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yj in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+refine(YfQh s t cursor stop bs tx msg fence first((ev,rec)::tail)owns Ren Res(YfAT s ev rec tail Act Tl)Hc Hst Ast(conj Lo1 Hi1)_ _ Dom Be _ Kfive).
*apply Kg;cbn;tauto.
*apply Kg;cbn;tauto.
*intros a A;apply Keep;right;right;left;left;exact A.
+intros a H;rewrite<-(Obs a H);destruct H as([A|A] &_);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qbv2.
Module Qbv3.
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
Import QbXS Qtv QCu QHf QZ Qqv Q54 QbO QwS QeN QaR QN Qae QoS.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
Lemma YhFR {F}(s x:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->rj_inv s ev rec tail l bs tx msg fence first x ->YjO s bs tx msg fence first ev ->YTR s ev tail ->YrT s x bs tx msg fence first ->YgRB s x ev ->forall hp owns,Y7 x bs tx msg fence first owns ->Yo x hp ->YfQy x x ev hp bs tx msg owns tail.
Proof.
intros N(_&Tl&_) ((_&Px&_&L) &_&Obs)Res Apart Step(Pub&Words)hp owns Rt H.
assert(Rx:YjO x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G&own&T&O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:YTR x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(YlG _ _ _ _ _ N p r I)as(High&Fr).
destruct(YaN _ _ _ N)as((_&Gap&_) &_).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab&ok&on&oo&oc&size&stride&T&_& (O1&O2&O3&O4&O5) &_&B&_).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(YBY s x p tab base len T _ _ Seg).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h&_&_&_&Top&_&Limit&_).
unfold Yo in Top;pose proof H as Hp;unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
destruct(YgEu x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)as(d&n&c&_&_& (Data&_&Cap) &Pos&_&_&_&End&Clear).
pose proof(proj1 Px)as Act.
intros l0 data count cap Slot(D&_&C)Fit Low.
rewrite L in Slot;injection Slot as<-.
rewrite Data in D;injection D as<-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64/\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab&keys&nodes&ord&max&size&stride&_&_&_&_&_&_&Cl).
destruct(proj2(Cl l d c L Data Cap(proj2 Small))Low(c-1)ltac:(lia))as((cursor&_&Bound&Bounded) &_).
change(w2n cursor<=scratchStart)in Bounded;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
End Qbv3.
Module Qbv4.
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
Import Qjt Qbv0 QbYO QbkR Qbv2 Qbv3 QbXf Qb83 Qtv QbhV Qee QCu QHf Qyq Qty QiA Qar QT Qkd Qan QaJ QbK Qaj Qqv QQ Qa6 Qab Qai QJ Qaa QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFS input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->Yad s ev ->YTR s ev tail ->forall t,evaluate(YA,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhFO input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
pose proof(Ygpb input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YFZ s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yac _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
exact(YhFQ input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))N(Yjq x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(YhFR s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X))
(Yjq x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(Yqg s x y _ _ _ _ _ Rel(YvM x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End Qbv4.
Module Qbv5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QoU Qbv4 Qbk5 Qbqw Qbkb Qtv QbVs Q6P QgR QbuF Qoc Qwc Q8Y Qqz Qbr0 QbNs Qyq QbVo Qdb Qar QT Qav QUe Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF Qaj QcM Qwo QaD QoT Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qm9 QJ Qaa QN QG Qat Qaz QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import Ast.
Import ListNotations.
Lemma YhFT input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->
~YhEB(dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w 255)) ->Head y/\YbS start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yh77 input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yae guestAst _ s0 D)as Base.
assert(FromHead:reached driver head YA en).
{ refine(YkU _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Ynu bs tx msg fence first x en eq_refl Targets)as Ready.
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
pose proof Je as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:Ycd en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))).
assert(Apart:YTR en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(YhFS input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P(path_mapped _ _ _ _ M Sys)Here Fetch B Loc Order ltac:(lia)TimeSys Len Orders Marks(proj1(proj1 Good)ev E)Buf Apart u Call)as(Post&PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(Yh72 cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path FromHead TimeSys _ ltac:(lia)Fetch Call After Before Je Orders Ready Good Len
L0 PL O BA Low SP Nib FP FB Ge(ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(Yguy en bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia)Before After Orders Marks Good Len
B Loc Order Fetch Call)as Advance.
destruct(Y7i en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)as(ws&item&initial&Placed& (Gap0&Safe) &Live0&Prefix).
destruct(Yg1J en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)as(kept&Common&Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed(conj _(fun parent A q I=>Safe parent A q(proj1(Sub q I))))Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qbv5.
Module Qbv6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QoU QgR Qoc Qlw Q8Y QbjR Qbqy Qbr0 Qbqz QbSQ Qyq QbVo Qdb Qar QY QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QbK Qaj QcM Qwo QaD Qbx Qa1 QQ QaK Qcg Qab Qai QaE Qm9 QJ Qac Qaa QN QG Qat Qea.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import Ast.
Import ListNotations.
Lemma YhFU input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfE start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->Yb1 x tx ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(n2w 71)) ->Head y/\YbS start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yh78 input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Ynu bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm&target&Msg&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:Yb1 en tx).
{ apply(YhK x en tx Fields);intros;reflexivity. }
split.
{ refine(YgFi main sys en u root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)Here Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(Ygc en en h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eq(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))))as(_& (X&R0&_) & (_&Lh) &Ih).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Fh:Yb1 h tx).
{ apply(YhK en h tx Fen);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory en). }
destruct(proj1(Ynu bs tx msg fence first en h Eq Ren)ev(proj1(proj1(proj1 X))))as(ch&tgt&PtrH&TgtH&Kh&Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(Yh74 input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ch tgt
D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh)))))Run Good)as(By&Jy&_).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head YA en).
{ refine(YkU _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(Yh75 input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(Y3X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0)). }
right;intros items Rows.
destruct(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as(ws&item&_&Work&_&_&_&Prefix&_).
exact(proj2(Ygsp input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items ws item kb
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End Qbv6.
Module Qbv7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Q6P QgR QfP QbuF Qoc QbuH Q8Y Qbv6 Qyq Qdb QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaD Qbx Qa1 QaK Qcg Qbk Qai QaE Qcr QJ QN QiR QG Qat Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfE start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhFV(codes:list N) (s t:S)j:Prop:=YbP s t j \/
(~YbP s t j/\exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
~YrK s b/\~Yrz s b/\
(List.In(w2n b)codes \/160<=w2n b<=164/\YhEB s)).
Definition YhFW(codes:list N):Prop:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut ->YkE x ->Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->YhFV codes(dec_clock x)y j ->Head y/\YbS start y.
Theorem YhFX input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yb1 x tx/\YeA bs tx msg fence first x/\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhFW YhEK ->YhEE start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Rest] &_)]|(NC&pc&b&Pc&Fetch&NE&NS&Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&Targets&kb&Layout).
unfold w2w in Fetch;rewrite<-Byte in Fetch.
rewrite Eq in*.
exact(YhFU input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qbv7.
Module Qbv8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Qbv5 Qbuo Q6P QgR QfP QbuF Qoc Qwc Q8Y Qyq Qbun Qbv7 Qdb QT QUe Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaD Qbx Qa1 QaK Qcg Qbk Qai QaE Qcr QJ QN QiR QG Qat Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfE start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhFY(codes:list N) (s t:S)j:Prop:=YbP s t j \/
(~YbP s t j/\exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
~YrK s b/\~Yrz s b/\
(List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\YhEB s)).
Definition YhFZ(codes:list N):Prop:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut ->YkE x ->Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->YhFY codes(dec_clock x)y j ->Head y/\YbS start y.
End Boundary.
Theorem YhFa start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\YfB x bs pl rows n bo arr tx log buf address msg fence first lo/\
exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhFZ start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhF4 ->YhFW start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhF1.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhF5 _ Byte No))))))]. }
destruct(classic(YhEB(dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhFT input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qbv8.
Module Qbv9.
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
Import QcI QfM QbVq QbT1 QHf QbNb Qn9 QeN QaR Qas Qae.
Open Scope N_scope.
Import ListNotations.
Import QblT Qbb5 QblS QbV Qkk Qaq.
Lemma YhFb(p r top:word 64)tail:List.In(p,r)tail ->exists child,List.In(child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u)rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as<- <-;exists top;now left.
- destruct(IH u I)as(child&J);exists child;now right.
Qed.
 
Lemma YhFc(s:state 64 HostMemory.HostMemory)ev rec tail bs pl tx msg fence first ws item:YaM s ev rec tail ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YaC s ws item ->Yks pl bs msg item ->
~YgN5 s ev msg ->YxB s msg ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yaw(Yev s p)item.
Proof.
intros C(owned& (_&_&_&_&_&_&_&BT&TF&FM&_) &Own)Cache Loc Active Clear p r I.
assert(No:~YgN5 s p msg).
{ destruct I as[E|J].
- injection E as<- <-;exact Active.
- destruct(YhFb p r rec tail J)as(child&Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_&End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End Qbv9.
Module QbvA.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmH QY QBs Qby QbRD Qgq Qh5 Qn9 QcZ QZ FrameIterationWork Qba QbV QaF Qbx Qa1 Qh4 QbO Qcg QjN QwS Qac Qjc Qa8 Qi1 QoS.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition saved_mark(s:S)r:Prop:=Yj s r 16=panSem.Word(n2w 0) \/w2n(Yaa(memory s)r 48)<=w2n(Yaa(memory s)r 8).
Definition saved_marks(s:S)(fs:list(word 64*word 64)):Prop:=forall p r,List.In(p,r)fs ->saved_mark s r.
Lemma YhFd root stack fs:nested_frames root stack fs ->forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r[Eq|I].
- injection Eq as<- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as<- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.
Lemma YhFe(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yd1 s t ev rec ->saved_marks s((ev,rec)::tail) ->saved_marks t((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(YaN _ _ _ N)as((_&Gap&_) &_).
assert(Band:YcMS ev rec r).
{ destruct I as[Eq|I];[injection Eq as<- <-;now left|].
right;split;[exact(proj1(YlG _ _ _ _ _ N p r I))|].
exact(YhFd _ _ _ N p r(or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(Y4Y ev rec r i Gap Band B D)). }
unfold saved_mark,Yj,Yaa;rewrite !K by lia;exact(Old p r I).
Qed.
Lemma YhFf(s:S)r parent prev kind m:saved_mark s r ->YiM s r parent prev kind m ->kind<>n2w 0 ->w2n(Yaa(memory s)r 48)<=w2n prev.
Proof.
intros[Bad|Bound] (_&V&K&_)NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(Yaa(memory s)r 48)<=w2n(theWord(Yj s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End QbvA.
Module QbvB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbv9 QbuF Q8Y Qbjg Qbb5 Qn9 QbV QeN QN Qae QbvA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Fixpoint packets_ordered(s:S)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>packets_ordered s tail/\
forall b len,YcJ s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b
end.
Definition YrF(s:S):Prop:=forall ev rec tail,YaM s ev rec tail ->packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail).
Lemma YhFg s:YrF s ->~YhEB s.
Proof.
intros O(ev&rec&tail&Chain&l&data&cap&p&r&b&len&Slot&D&C&Small&Low&I&Rel&Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain))data(8*cap)_ p r I b len(or_introl Rel)).
right;exists l,cap;auto 6.
Qed.
Lemma YhFh s t frames:packets_ordered s frames ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->packets_ordered t frames.
Proof.
induction frames as[|[ev rec]tail IH];[auto|].
intros(Old&Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r(or_intror I))].
- intros b len A p r I a n B.
exact(Before b len(Back ev rec(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Definition YhFi(s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n hp.
Lemma YhFj s ev rec tail bs tx msg fence first hp:YaM s ev rec tail ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->YhFi s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(YhFb p prev rec tail I)as(ch&J).
assert(Edge:Yxt s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycr s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(YgtH s bs tx msg fence first p prev[]Single LogP)as RX.
destruct RX as(h&_&_&_&Top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
unfold Yo in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
exact(proj2(proj2(Bound a n Item))).
Qed.
Lemma YhFk s t ev rec tail hp:packets_ordered s((ev,rec)::tail) ->YhFi s tail hp ->
(forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->packets_ordered t((ev,rec)::tail).
Proof.
intros(Older&Before)Below Back Advance;split;[exact(YhFh s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _(Below p r I a n Back)New)].
Qed.
End QbvB.
Module QbvC.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmH QbvB QbRD Qgq Qh5 Qn9 QcZ QZ FrameIterationWork Qba QbV QaF Qbx Qa1 Qh4 QbO Qcg QjN QwS Qac Qjc Qa8 Qi1 QoS.
Import QbvA.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFl(s t:S)ev rec tail root stack child fresh kind msg:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->YrF s ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->saved_mark t fresh ->kind<>n2w 0 ->YiM t fresh ev rec kind msg ->Yd1 s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len) ->
(forall b len,~YcJ t child b len) ->YrF t.
Proof.
intros C N(_&Full&_)Old Et Ct Mark NZ Link Obs Parent Empty e top rest(E&R&Chain).
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _(proj2(proj2 C))
(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
2:{ intros p r[Pair|I].
- injection Pair as<- <-;exact Mark.
- exact(YhFe s t ev rec tail root stack N Obs(proj2(Old ev rec tail C))p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(YhFh s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
- injection Pair as<- <-;exact Parent.
- destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1X s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhFm head n:Yzn 1 head=Some n ->YrF(Yc0 head).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(Yda2 head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(YlC _ e r _ Ch _(spill_root(Yc0 head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q[Pair|I];[injection Pair as<- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev[]].
Qed.
Definition YhFn head(cut:N) (Valid:S->Prop):Prop:=forall a b,Qbx.driver_prefix head a ->Yam Yap a=true ->evaluate(YU,dec_clock a)=(None,b) ->Yam Yap b=true ->cut<clock b ->Valid a ->Valid b ->YrF a ->YrF b.
Lemma YhFo head cut(Valid:S->Prop)n:Yzn 1 head=Some n ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Valid x) ->YhFn head cut Valid ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YrF x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(YhFm head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After(Prior a P On ltac:(lia))
(Prior b(Qbx.prefix_next head a b P On Iter)Next After)(IH On ltac:(lia))).
Qed.
Lemma YhFp(s t:S):Yl t=Yl s ->YrF s ->YrF t.
Proof.
intros Frame Old ev rec tail(E&R&Ch).
assert(C:YaM s ev rec tail).
{ rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
exact(conj E(conj R(Yie t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch))). }
split.
2:{ unfold saved_marks,saved_mark,QY.Yj;rewrite(f_equal(@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(YhFh s t _(proj1(Old ev rec tail C))).
intros p r I b len.
change(YcJ(Yl t)p b len ->YcJ(Yl s)p b len).
now rewrite Frame.
Qed.
End QbvC.
Module QbvD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY QbvB QbRD Q8Y Qgq Qh5 Qn9 QZ QfQ QbV QaF QbO Qbk QwS Qce QeN QN Qa8 Qi1 Qae QoS QbvA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
 
Lemma YhFq(s t:S)ev rec tail root stack hp:spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->(packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)) ->YhFi s tail hp ->Ya5 t ev rec ->Yd1 s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->YrF t.
Proof.
intros C N Full Old Below(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
destruct(YaN _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _ C(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
split;[|exact(YhFe s t ev rec tail root stack N Obs(proj2 Old))].
refine(YhFk s t ev rec tail hp(proj1 Old)Below _ Advance).
intros p r I.
destruct(YlG _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y1X s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhFr(s t:S)ev rec tail root stack bs tx msg fence first hp:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->Ya5 t ev rec ->Yd1 s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->YrF t.
Proof.
intros C N(_&Full&_)Old Read Chain H.
exact(YhFq s t ev rec tail root stack hp(proj2(proj2 C))N Full(Old ev rec tail C)
(YhFj s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.
Lemma ordered_pop(s t:S)child top ev rec tail root stack bs tx msg fence first hp:YaM s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yuh s child top((ev,rec)::tail) ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((child,top)::(ev,rec)::tail) ->Yo s hp ->Ya5 t ev rec ->Yd1 s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->YrF t.
Proof.
intros C Nested(_&Full&_)Old Read Chain H.
pose proof(YhFj s child top((ev,rec)::tail)bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top((ev,rec)::tail)C)as((PrevOrd&_) &Marks).
assert(Order:packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r(or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
refine(YhFq s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r(or_intror I)).
- intros p r I;exact(Bound p r(or_intror I)).
Qed.
End QbvD.
Module QbvE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbaF QbVs Q6P Qbhk QLP QbvC QbvD QbvB Qoc QbRm QbaG QbaH Q8Y Q45 QO6 QY Qj2 Qfa Qes QaJ QZ QcW FrameIterationWork QbZ QfQ QbV QaF QcM QaD Qbx QQ QbO Qbk Qs5 Qab QjN QaE Qcr QzT QbCX QqQ QoF QeN Qkk QN Q8I QiR Qat.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhFs(s t:state 64 F)ev rec tail root stack l(op:word 8):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yp9(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->Good s ->YaM s ev rec tail ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YrF s ->YrF t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(Yev s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(_&Del).
destruct(Ye41 s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
refine(YhFr s t ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Read Res H(proj1 End)Obs _).
intros b len Item;left;destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma YhFt(en out:state 64 F)root stack ev rec tail l(op:word 8):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YrK en op \/Yrz en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(YA,en)=(None,out) ->Good en ->YaM en ev rec tail ->YeA bs tx msg fence first en ->Ycr en bs tx msg fence first((ev,rec)::tail) ->YrF en ->YrF out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcE en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
change(w2n hp<=scratchStart)in Hi.
destruct(YfgH en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yesu en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yesn en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgCj ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdA en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfgF en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg4A en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yed en ev a ->memory out a=memory en a).
{ intros a A;destruct(YyH en ev rec hp a(YeM en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfNd ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhFr en out ev rec tail root stack bs tx msg fence first hp Chain N
Ps Old Read Res Hp(proj1 Wo)Obs _).
intros b len A;left;exact(YgWn en out ev rec Act Own b len A).
Qed.
Lemma YhFu(start head x y:state 64 F)j:mapped head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Qbx.driver_prefix head x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YeA bs tx msg fence first x ->Good x ->evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->YrF x ->~YrF y ->Qbhk.log_pending(dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &R) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Yck head x P)).
destruct(YmY _ _ _(proj1 Mx)Run W)as[Finish|(pc&u&b&w&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(Ynu bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(YhFp x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(Yp9(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(YhFp u y End).
exact(YhFs(Ybk(Ya0(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(Yie(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yku(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
destruct(classic(YbP(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(YrK en b \/Yrz en b)).
{ intro Short;apply Bad;apply(YhFp u y End).
exact(YhFt en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(Yie(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yku(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
change(~YrK en b/\~Yrz en b);tauto.
Qed.
End Bank.
End QbvE.
Module QbvF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbv8 Q6P Qbhk QfP QbvE QbvC QbvB Qoc Q8Y Qdb QaJ QcW FrameIterationWork Qba QbZ Qak QaD Qbx Qa1 QQ Qcg Qbk QaE Qcr Qjc QN QiR Qat.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfE start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhFv(codes:list N) (s t:S)j:Prop:=YbP s t j \/
(~YbP s t j/\exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
~YrK s b/\~Yrz s b/\
List.In(w2n b)codes).
End Boundary.
End QbvF.
Module QbvG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjt Qbkj Qbrb Qbkk Qbkd Qbkm Qbkp Qbkh Qb83 QbVs Q6P QbvC QbvD QbRF QbvB Qoc Q8Y QbiC Qbi9 QbbA Qyq QbVo Qty Qdb Qar QT Qfa Qan QaJ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qqv QQ Qbk Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhFw input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YrF s ->YrF t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Old.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(Yh8S input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Et&Ct&_) &_&Obs).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YhFr s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Stt Obs _).
enough(H:Ygv0 s t bs tx msg fence first ev hp).
{ destruct H as(Del&Vector).
intros base len[D0|(q&c0&S0&Data&Size&Small&Heap&Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet&_).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(YgvA s ev l hp bs tx msg fence first t Slot _).
refine(YgvJ s ev rec l hp bs tx msg fence first main sys t lower
Ms(proj1 Live)Site Fetch Fr Gap(YcE s ev rec Live)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(YgvG input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(YgvE input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(YgvD input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem YhFx input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YeA bs tx msg fence first s ->YrE msg tx s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>saved_log_left s op) ->Yrc s t j(fun _ op=>Ygqz s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(YhFp u t End).
refine(YhFw input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After(Y76 msg tx s en eq_refl Orders)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Ynu bs tx msg fence first s en eq_refl Ready) (YhFp x en eq_refl Edge)).
Qed.
End QbvG.
Module QbvH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qwk QbaK QbY6 Qbhi QbvD QbvB QiE Q8Y QJ9 Qj2 Qes QaJ QbV QSD QtV QQ QbO Qbk Qs5 QwS QJ QeN QN QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFy(s t:S)ev rec tail root stack bs tx msg fence first hp:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->YdA s t ev rec ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->YrF t.
Proof.
intros C N Pack Old Read Res H(Exec&Obs)Cells.
refine(YhFr s t ev rec tail root stack bs tx msg fence first hp C N
Pack Old Read Res H(proj1 Exec)Obs _).
destruct(YaN _ _ _ N)as((Fr&_) &_).
intros b len A;left;exact(Y8b s t ev rec Fr(proj1 Pack)Cells b len A).
Qed.
Lemma YhFz input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YA s ->
(w2n op=53 \/w2n op=86 \/w2n op=87) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->evaluate(YA,s)=(None,t) ->YrF t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;assert(Test:w2n op=53 \/exists c,w2n op=YFy c)by(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);destruct Test as[Code|(c&Code)];rewrite Code in Fetch.
- exact(YfMh input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- exact(YfLi c s t ev rec Fetch M Fr Gap(proj1 X)Call).
- intros a A _;exact(Ygq6 input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(Ygq5 c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.
Lemma YhG0 input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YA s ->Ykn op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->evaluate(YA,s)=(None,t) ->YrF t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
- exact(YTi input ctxt s0 k s t ev rec _ D Site(proj2(YgWu op Cases))Fetch M Fr Gap(proj1 X)Call).
- intros a A _;destruct(YgWu op Cases)as(Check&Price).
exact(YgWv input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End QbvH.
Module QbvI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbaT Qbcy Q1Z Qba0 Qbhs QfP QbvH QbvC QbRF QbvB Qoc QbXw Q8Y Qbi0 QbbA Qdb Qar QO6 QT Qan QaJ QZ FrameIterationWork QbZ QfQ QaF Qwo QaD QoT Qqv Qbk Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhG1 input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in((op=49 \/op=63 \/op=59) \/ (op=60/\Yd9 s)) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YeA bs tx msg fence first s ->YrF s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YrF t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Read Old Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read C Hp _ _).
- destruct Kind as[Kind|(-> &Copy)].
+destruct(Ygdq input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
+destruct(YgFl input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
- intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
destruct Kind as[Kind|(-> &Copy)].
{ exact(YgXA input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp x(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YgWP input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)).
Qed.
Theorem YhG2 input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeA bs tx msg fence first x ->YkE x ->YrF x ->~YrF t ->Yrc s t j(fun _ b=>YgqS s b) ->Yrc s t j(fun _ b=>Ygqi s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:intro Kind;apply Bad;apply(YhFp u t End);refine(YhG1 input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo
D _ Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start x en eq_refl(N.le_sub_l _ _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
(Ynu _ _ _ _ _ x en eq_refl Read) (YhFp x en eq_refl Old)Fetch Call).
- now left.
- right;exact(conj Kind(proj1(YqM x en Fuel eq_refl))).
Qed.
End QbvI.
Module QbvJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL QIx QCV QbbE QbvH QbvC QbRF QbvB Qoc QbXw Q8Y Qbfq Qbi4 QbgO QbbA Qbi2 Qbaa QbgS Qyq QbVo Qdb Qar QO6 QT Qd2 Qj2 Qan QaJ QZ FrameIterationWork QbZ QfQ QaF Qwo QaD QoT Qgv Qqv Qai QJ Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhG3(x t:S)j(R:S->word 8->Prop)(test:N->Prop):let s:=dec_clock x in
YrF x ->~YrF t ->Yrc s t j(fun _ op=>R s op) ->
(forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YU s YA en ->R s op ->test(w2n op) ->eval en Yaq=Some(ValWord(w2w op)) ->evaluate(YA,en)=(None,u) ->YrF en ->YrF u) ->Yrc s t j(fun en op=>R s op/\~test(w2n op)).
Proof.
intros s Old Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YhFp u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(YhFp x en eq_refl Old)).
Qed.
Theorem YhG4 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb1 s tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YrF s ->YrF t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows)
(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved Old.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YSU ev rec a \/Yex ev rec a) ->YeF ev rec a ->cellP s ev rec a(memory s a) ->Yfx s t tx msg/\YdA s t ev rec/\YeT s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgXL input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(YgnB input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(YgnF input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(Ykg s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_&Bank&_).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Bank _).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp x(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x(or_intror(conj Cls(conj Unt(conj Rx Skip))))Hand Cell)))).
Qed.
Theorem YhG5 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb1 x tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeA bs tx msg fence first x ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>Ygql s op) ->Yrc s t j(fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(YhG3 x t j Ygql(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhG4 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor _ Before After(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Ynu bs tx msg fence first x en Eq Read)Old).
change(Yb1(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End QbvJ.
Module QbvK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbS8 QbVs Qbcj Qbck Q6P QfP QbvJ QbvD QbRF QbvB Qoc Q8Y Qbi9 QbbA Qbi8 Qdb Qe7 Qcx FrameIterationWork QaF QbK QaD QQ QbO Qbk Qab QJ Qac Qaa QN QG Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhG6(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in
mapped start ->reached QG.entry_call start YU s ->Y8 x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YkE x ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>Ygqt s op) ->Yrc s t j(fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(YhG3 x t j Ygqt(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:Y8 en)by(change(Y8(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(YqM x en Fuel Eq))as Copy.
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Yt6 start x en Eq Le Bank)as Bn.
destruct(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &Res) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(YuL en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybp en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydw en ev)as Al.
destruct(YgEd start en u root stack ev rec tail l(w2n op)_ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
destruct Rt as(hp&_&_&_&H&_&Max&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(YgdM start en u root stack ev rec tail l(w2n op)_ _ bs tx msg fence first hp C H Max(proj1(proj1 Head)ev Ev)M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(YhFr en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old(Ynu _ _ _ _ _ x en Eq Read)C H(proj1 St)Obs(YgdP en u ev rec l hp(proj2(proj2(proj2 X)))Origin)).
Qed.
End QbvK.
Module QbvL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTY Qwk Qbhp QbaN Qbhr QbvH QbvB Q8Y Qj2 Qes QaJ QbV QQ QbO Qbk QJ QeN QN QG Qae QSg.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhG7 input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YA s ->
(w2n op=64 \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->evaluate(YA,s)=(None,t) ->YrF t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(YTi input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap(proj1 X)Call).
- exact(YfUJ input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- intros a A _.
exact(YgqK input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N X Res Call a A).
- intros a A _.
exact(YgqL input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.
Lemma YhG8(s t:S)ev rec tail root stack bs tx msg fence first hp l op:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YrF s ->YeA bs tx msg fence first s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n hp<=scratchStart ->YdA s t ev rec ->YgqO s t ev rec op ->YrF t.
Proof.
intros C N X Old Read Res H Max Bank(_&_&_&Low&Cells).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H Bank _).
intros a A _;exact(YgX2 s t root stack ev rec tail l hp N X H Cells(fun x _ B=>Low x ltac:(lia))a A).
Qed.
End QbvL.
Module QbvM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbhn Qbhq Qbhr Q6P Qbhk QbvH QbvC QbvL QbvB Qoc Q8Y QbbA Qdb Qfa Qes FrameIterationWork QbZ QbV QaF QQ QTR QbO Qbk Qi2 QiC QjN QaE QqQ Qm9 QJ QN QG Qat Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhG9 input ctxt s0 k(x y:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached QG.entry_call start YU(dec_clock x) ->Y8 x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->YrF x ->~YrF y ->Qbhk.log_pending(dec_clock x)y j ->Yrc(dec_clock x)y j(fun _ b=>YgqQ(dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad[Clean|(NC&pc&b&Pc&Fetch&Other)].
{ now left. }
pose proof(YkU _ _(dec_clock x)y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YmY(dec_clock x)y j(proj1 M)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _(conj Call(conj End _))))).
{ exact(YkU _ _(dec_clock x)y j pc(proj1 M)(reached_root _ _)Step W NC Pc). }
assert(Fail:~YrF u)by(intro Yes;exact(Bad(YhFp u y End Yes))).
pose proof(Yhq(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(Yku(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(Ynu bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhFp x en eq_refl Old)as Oe.
assert(C:YaM en ev rec tail)by exact(conj Ev(conj Cur(Yie(dec_clock x)en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs)ev Ev)as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&Hp&_&Max&_) &_) &_).
assert(LoadOk:YgqF(dec_clock x)b).
{ destruct Other as(I&E&Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(YhFz input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:YgqH(dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(YhG0 input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:YgqM(dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(YhG7 input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;change(YF x ev)in Ev;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(YcE en ev rec(proj1 Xe))as Low.
refine(YhG8 en u ev rec tail root stack bs tx msg fence first hp l(w2w b)C Nest Xe Oe Re Res Hp Max _(YgqR input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap(proj1 Xe)Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=YK7 rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(YfNW en u ev rec Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
- exact(YfPT input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
Qed.
End QbvM.
Module QbvN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaN Qbhs QbaO Q6P Qbhk QiM QfP QbvM QbvH QbvC QbvB Qoc Q8Y QbgA QbbA Qdb Qav Qfa Qes Qan QaJ FrameIterationWork QbZ QfQ QbV QaF Qaj Qoo QQ QbO Qbk QjN QaE QqQ QJ Qkk Qaa QN Qaq QG Qat Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhGA input ctxt s0 k(x t:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YkE x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached QG.entry_call start YU(dec_clock x) ->Y8 x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YU,dec_clock x)=(None,t) ->source_work YI YU(dec_clock x)=Some j ->YrF x ->~YrF t ->Qbhk.log_pending(dec_clock x)t j ->Yrc(dec_clock x)t j(fun _ b=>YgqS(dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(YhG9 input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Pre&_).
destruct Mid as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ymy en(w2n op)))as[Test|No].
2:{ destruct(YgFp en(w2n op)No(YgqT _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(YqM x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE x ev rec Live)as Low.
pose proof(Yn _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(Yhq x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(Yku x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(Ynu bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhFp x en eq_refl Old)as Oe.
assert(C:YaM en ev rec tail)by exact(conj Ev(conj Cur(Yie x en _ _ _ eq_refl Spill))).
destruct Bank as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&_) &_).
pose proof(YSl start en M(Yae guestAst _ s0 D)Hit)as KR.
destruct(YgFm input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)as(_&Keys&Keep).
destruct(Ygmj input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
destruct(YgX4 input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_&Cells).
apply Lost;apply(YhFp u t End).
refine(YhFy en u ev rec tail root stack bs tx msg fence first hp C Nest(proj1(proj2 Xen))Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(YgX2 en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(YJH en ev rec hp a(YeM en ev rec Full)Fr Ptr A Fit)as(base&len&R&Cw).
destruct Cen as(owns&_&Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YB in Cw;apply Keep;lia.
Qed.
End QbvN.
Module QbvO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QfP QB3 QbvH QbvJ QbRF QbvB Qoc QbXw Q8Y Qbi4 QbbA Qbi6 Qq8 QbZo QbZp Qyq QbVo Qdb Qar QT QUe Qcx FrameIterationWork QaF QaD QoT QQ Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem YhGB input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU s ->lower<=clock(snd(evaluate(main,sys))) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YkE x ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>saved_self_left s op) ->Yrc s t j(fun _ op=>Ygqq s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(YhG3 x t j saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)as(((H&Xs) &Chain) &_).
destruct(Ypv bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(YqM x en Fuel Eq))as Copy.
pose proof(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(Yn _ _ _ _ _ _ At Site)as Here.
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp en ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(YhFy en u ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old(Ynu _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(YgFy input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call))_).
intros z Own High.
destruct(YEw en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgW9 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End QbvO.
Module QbvP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkp Qag QU Qax Qcc QaJ QkV Qdu Qno QaqW QaE QN Qmz Qat.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YhGC {F}(s t:state 64 F):code s=Yh ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->Ybpe(globals s) ->Ybpe(globals t).
Proof.
intros C Fetch Run Order.
destruct(YaL YI YA s)as(k&W).
set(en:=YaZ s(n2w 85)).
assert(Op:Ya en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>Ye0S en z(n2w 85)r C Op eq_refl Order)as Cursor.
destruct(Yha s t _ k C Fetch Run W)as(z&j&J& [(rv&Body& -> &_)|(exn&h&Body&Error&_)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec&Cur&Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
assert(Cz:code caught=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site YDc neutral Yv0=true/\check_live false Yv0=true/\Yqq Yv0)by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex&Live&Safe).
exists rec;split.
+rewrite(Yar _ _(proj2 active_writer_table)(Yv0,caught)Cz eq_refl _ _ Error);exact Cur.
+exact(YY7 Yv0 caught t(w2n rec)None Cz Ex Live Safe Ord Error I).
Qed.
End QbvP.
Module QbvQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ0 QbvP QY Qd2 Qgq QaJ QZ Q4N Qap QaF QbK Qgv Qbk Qno Qce Qby QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Definition YhGD {F}(s t:state 64 F)ev rec:=forall a,YKB ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->YeF ev rec a ->memory t a=memory s a.
Theorem YhGE {F}(s t:state 64 F)ev rec l:code s=Yh ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->Yad s ev ->Ya5 t ev rec ->YhGD s t ev rec ->
(forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Y9V(w2n fp)(globals t)) ->Yd1 s t ev rec/\placeP t ev rec l/\Yad t ev.
Proof.
intros C Fetch Run Fr Gap((St&Bank&Record) &Pl&Log)Buf Stack Watch Mono.
pose proof St as(E&R&_&b&sp&cap&fp&top&B&_&K&_&_&_&_&T&Fp&_&Ord&_).
destruct Bank as(base&size&ptr&B0&K0&T0&Top&Apart).
rewrite T in T0;injection T0 as<-;rewrite B in B0;injection B0 as<-;rewrite K in K0;injection K0 as<-.
assert(Order:Ybpe(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(YhGC s t C Fetch Run Order)as(r&Cr&f&p&Fp' &Ptr&_&Limit).
pose proof Stack as(Et&Rt&_);rewrite Rt in Cr;injection Cr as<-.
destruct Record as(e&r&A&Cur&_&Low&_&Saved).
unfold YF in E,A;rewrite E in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yd1 s t ev rec).
{ intros a(H&D).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i&I& ->)|Large];[rewrite Yq by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;rewrite Yq in Band by lia;lia. }
assert(Keep:forall i,List.In i[8;24;32;40;88;232] ->Yj t ev i=Yj s ev i).
{ intros i I;cbn[List.In]in I;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]];intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Yq in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+split;[exact Stack|split].
*exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
*exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]. }
unfold Yj,Yaa in*;rewrite !Link by lia;exact Saved.
+split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w&Fw&Rest);destruct(Mono w Fw)as(w' &Fw' &Le).
exists w';split;[exact Fw'|].
unfold Yj in Keep;unfold Yaa in*;rewrite !Keep by(cbn;auto 8);lia.
Qed.
End QbvQ.
Module QbvR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbvQ QO6 QZ Qap Qbk Qs5 QiJ QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Import ListNotations.
Lemma store_scratch {F}(s t:state 64 F)ev rec hp:YBU s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=scratchStart ->YhGD s t ev rec ->forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;lia).
assert(Band:w2n rec+104<=w2n x/\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(YyH s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End QbvR.
Module QbvS.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbjf Qbh7 Qbjz QbZk QB3 Qwc Q9Q Q8Y QbZ0 Qyq QbvQ QbvR Qty Qar QT QUe Qgq Qes Qan Qxq Qcx QaJ QZ Q4N QfQ QaF QbK QaD QoT Qgv QQ QbO Qs5 Qai Qce Qaf Qao QJ QaV QeI QeN Qaa QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem YhGF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yd1 s t ev rec/\placeP t ev rec l/\Yad t ev/\
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YKB ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t/\Ya5 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(Ygtr input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
- destruct(YgtF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt&Stack).
assert(Watch:YhGD s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(YgW5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(Ygoy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Y9V(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(YaO _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(Yg6d s t(w2n fp)lower None Code _ Call Logic.I ltac:(lia)_).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start x p lower M Base U P Al(Qaa.Yn _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(YhGE s t ev rec l Code Fetch Call Fr Gap(conj(proj1 X)(proj2(proj2 X)))Buf Stack Watch Mono)as(Obs&Place&Buffer).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp(YeM s ev rec(proj1(proj1(proj2 X))))Fr Gap Hp Limit Watch).
Qed.
End QbvS.
Module QbvT.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbY6 QfP QbvJ QbvD QbRF QbvB Qoc Qwc Q8Y Qqz QbbA Qbi6 Qbi8 Qyq QbVo QbvS Qdb Qar QT QUe Qan Qxq FrameIterationWork QaF QaD QoT QQ Qai QJ Qaa QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem YhGG input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU s ->lower<=clock(snd(evaluate(main,sys))) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YkE x ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>Ygqq s op) ->Yrc s t j(fun _ op=>Ygqt s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(YhG3 x t j Ygqq(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
pose proof(Ypv bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(Ynu bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix& (child&rr&a&b&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
pose proof St as(E' &_);pose proof(proj1 Se)as Ee.
unfold YF in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as<-;injection Ee as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
destruct(YhGF input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys(Yn _ _ _ _ _ _ At Site)Time N X(C ev rec tail Chain)
(proj1(YqM x en Fuel Eq))J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)Key(proj1(proj2 Target)) (proj2(proj2(proj1 Ix)))Older Above Stop Target(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)Buf)as(Obs&Place&Buffer&Hot).
refine(YhFr en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Target(C ev rec tail Chain)Hp(proj1(proj1 Place))Obs _).
intros base len A;left;exact(Y8b en u ev rec Fr(proj1(proj1(proj2 X)))Hot base len A).
Qed.
End QbvT.
Module QbvU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QkL QfP QB3 QbvH QbvJ QbRF QbvB Qoc QbXw Q8Y Qbfq Qbi0 Qbd3 QbbA Qbi2 QbgM Qyq QbVo QblW Qdb Qar QO6 QY QT Qav QUe Qj2 Qcx QaJ QZ FrameIterationWork QfQ QaF Qaj QaD QoT QQ Qbk Qai QJ Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhGH input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YrF s ->YrF t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdA s t ev rec/\YeT s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YSU ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygn8 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YJR s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
refine(YhFy s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read(Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(Watch 72(or_introl eq_refl)))_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp x(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(Ygwy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell))).
Qed.
Theorem YhGI input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YkE x ->YeA bs tx msg fence first x ->YrF x ->~YrF t ->Yrc s t j(fun _ op=>Ygqi s op) ->Yrc s t j(fun _ op=>Ygql s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(YhG3 x t j Ygqi(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhGH input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(proj1(YqM x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Ynu _ _ _ _ _ x en Eq Read)Old).
- change(Yb1(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End QbvU.
Module QbvV.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q6P Qbhk QfP QbvI QbvK QbvN QbvJ QbvO QbvT QbvU QbvB Qoc Qwc Q8Y Qbi9 QbbA Qyq Qdb Qar QT QUe Qan Qxq FrameIterationWork QaD QoT QQ Qab Qai QaE QJ Qaa QN QG Qat Qaz QdX Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem YhGJ input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU s ->lower<=clock(snd(evaluate(main,sys))) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YkE x ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrF x ->~YrF t ->Y8 x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->Qbhk.log_pending s t j ->Yrc s t j(fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(Yn _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(YhG6 start x t bs pl rows n bo arr tx log buf address msg fence first lo j
M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(YhGG input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(YhGB input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(YhG5 input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(YhGI input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(YhG2 input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys At U P Time ltac:(lia)B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(YhGA input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo
D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End QbvV.
Module QbvW.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbuo QbVs Q6P Qbhk QfP QbvF QbvG QbvV QbRF QbvB Qoc QfL Qwc Q8Y Qyq QbVo Qdb Qar QT QUe Qan Qxq FrameIterationWork QaD QoT QQ Qai QaE QJ QN QG Qat Qaz QdX Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem YhGK input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU s ->lower<=clock(snd(evaluate(main,sys))) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YkE x ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrF x ->~YrF t ->Y8 x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YeQ bs pl rows n bo arr tx log builder msg fence first(dec_clock t) ->Qbhk.log_pending s t j ->YhFv YhF4 s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(YhGJ input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(YhFx input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)
(Ynu bs tx msg fence first x s eq_refl Ready)
(proj1(proj2 Before))
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)B After(Yjj _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout)Post(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)
(Yt6 _ x s eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)Joint Edge Bad Mid)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|].
destruct Pending as[Finish|(NC&_)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter&Accounts) &Ext) &Store) &Self) &LoadNo) &Sstore) &Logs) &Kill).
destruct Filter as(AfterMem&Bytes).
destruct AfterMem as((((Bytes0&NotEarly&Short&_) &_) &_) &_).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold Yfr in Bytes;cbn[List.In]in Bytes.
unfold YhF4;cbn[List.In];lia.
Qed.
End QbvW.
Module QbvX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbVu Qlw QbVo QT QU Qde QcW FrameIterationWork Qba QbZ QcM Qbx Qa1 QQ QaK Qcg Qab QaE QaC QbpE QJ Qac QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
Lemma YhGL {F}(head a b:state 64 F):Qbx.driver_prefix head a ->Qbx.driver_prefix head b ->clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qbx.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(YeL x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y(IH ltac:(lia))Pr On ltac:(unfold C;lia)Step). }
exact(YgNI head C a b(Trace a A(N.le_refl _))B(fun _=>eq_refl)ltac:(lia) (eq_sym Eq)).
Qed.
Lemma YhGM {F}(s t mid:state 64 F)k:code s=Yh ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->evaluate(YfX,Ya0 s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->YbP s t k.
Proof.
intros C E W Sel Done.
destruct(YahL _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YSx _ _ _ _ _ Body B)as(mid0&j&h&Select&J&Finish&H& ->).
change(evaluate(YfX,Ya0 s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct(YahM _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- destruct(YSh _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N).
unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
Theorem YhGN {F}(head mid b:state 64 F):mapped head ->reached driver head Ybu mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,b) ->YYs head mid b ->exists x z j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,z) /\Yam Yap z=true/\
clock z=clock b/\Yl b=Yl z/\
source_work YI YU(dec_clock x)=Some j/\YbP(dec_clock x)z j.
Proof.
intros M Hit Done Run(pre&next&Pr&Enter&Iter&Next&_&_&Tick&_).
destruct(Yh4T head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcQ(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(YfX,?st)]=>change(evaluate(YfX,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaL YI YU(dec_clock x))as(j&W).
assert(Ident:z=next)by exact(YhGL head z next(prefix_next head x z Past On Step)
(prefix_next head pre next Pr Enter Iter)Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _(conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(YhGM(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Step W Sel Done).
Qed.
End QbvX.
Module QbvY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpD QbpC QbvF Qlw QT QU Qbc Qaqd QaJ QcW FrameIterationWork Qba QbZ Qak QaX Qbx Qa1 QaK Qcg QaE Qcr Qaf QJ Qac QahH QbE Qaa QN QG Qat QbH7 QZ1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation system_body:= (Yi guestFn_process_unchecked_system_transaction).
Lemma YhGO {F}(u x:state 64 F):follows_route dispatch_edges YU u YA x ->exists pc,eval u(Ya9(strlit "ev")0)=Some pc/\x=Ybk(Ya0 u)pc.
Proof.
intros R.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=Ya0 u).
{ exact(Yh4K _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct R as(q&c&Q&C&R);injection Q as<-.
destruct R as(q&d&Q&D&R);injection Q as<-.
destruct R as(q&e&Q&E&R);injection Q as<-.
destruct R as(q&f&Q&F0&R);injection Q as<-.
destruct R as(q&g&Q&G&_& ->);injection Q as<-.
inversion C;subst;inversion D;subst;inversion E;subst;inversion F0;subst;inversion G;subst.
match goal with H:eval _(Const _) =Some _|- _=>injection H as<- end.
eexists;split;[|reflexivity];assumption.
Qed.
Lemma YhGP {F}(u x y z:state 64 F)j:follows_route dispatch_edges YU u YA x ->code x=Yh ->evaluate(YA,x)=(None,y) ->~YbP u z j.
Proof.
intros Path Code Call(mid&t&r&Step&Done&_).
destruct(Yh4L u x y Path Code Call)as(v&Sel&Frame&T&Keys).
rewrite Step in Sel;injection Sel as<-.
unfold Ya in Done;rewrite(Keys _(or_introl eq_refl))in Done.
pose proof(YaS u(strlit "done")(n2w 0))as Off.
unfold Ya in Off;unfold Ya0 in Done;rewrite Off in Done;discriminate Done.
Qed.
Import SourceSemantics.
 
Theorem YhGQ(start sys head a b:state 64 HostMemory.HostMemory) (op:word 8)codes:code start=Yh ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->YYs head a b ->List.In(w2n op)codes ->~YeK a op ->exists x y j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
clock y=clock b/\Yl b=Yl y/\
source_work YI YU(dec_clock x)=Some j/\
YhFv codes(dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run(pre&next&_&_&_&Next&_&_&Tick&_)I Price.
destruct(YdZV _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter&Seen&R).
destruct(Yffi start sys iter C Base Seen)as(h&x&Visit&Past&On&Eq).
assert(h=head)by(exact(YXh sys h head(YP _ _ C _ _ Base)Visit Hd)).
subst h iter.
pose proof(YP _ _ C _ _(Yn _ _ _ _ _ _ Base(Yn _ _ _ _ _ _ Hd At)))as Code.
destruct(Yh4M _ a b R Code Run)as(y&Step&Frame&T&Guard).
destruct(YaL YI YU(dec_clock x))as(j&W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _(conj T(conj(eq_sym Frame)(conj W _))))))).
- destruct(YeL next Next)as(v&_&_&Pos).
unfold Yam in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)Yap)with(eval x Yap).
rewrite(proj2(N.eqb_neq _ _)Pos).
destruct(YeL x ltac:(exact On))as(w&G&NW&_).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(YhGP _ _ _ _ j R Code Run)|].
destruct(YhGO _ _ R)as(pc&Pc& ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _(conj _ I)))).
+intro Early;apply Price;right;left;exact Early.
+intro Short;apply Price;right;right;exact Short.
Qed.
End QbvY.
Module QbvZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QbvX QbvY QbvF QbuH Qlw Qar QT FrameIterationWork Qba Qbx Qa1 QQ QaK Qbk Qfq QaE Qcr QJ QN QG Qat.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Yl3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yet x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YtP(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGR(start sys head:S)cut codes:let main:=Yi guestFn_process_unchecked_system_transaction in
code start=Yh ->mapped head ->reached QG.entry_call start main sys ->reached main sys driver head ->
(forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut ->source_work YI YU(dec_clock x)=Some j ->YhFv codes(dec_clock x)y j ->RH y) ->YhEJ bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(YhGN head a b Mh Hit Done Run Origin)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Clean).
exact(Y3X bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work(or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~YeK a op ->RH b).
{ intro Price.
destruct(YhGQ start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Case).
exact(Y3X bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End QbvZ.
Module Qbva.
Import QbiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpD QbpC QbvF Qlw QT QU Qbc Qaqd QaJ QcW FrameIterationWork Qba QbZ Qak QaX Qbx Qa1 QaK Qcg QaE Qcr Qaf QJ Qac QahH QbE Qaa QN QG Qat QbH7 QZ1.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import SourceSemantics.
Import QbiC QbbA QcW Qbaj QfL Qcr QtV QCx QeF Qei QQ QiR Qbuo Qm9 QbbN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGS(s t:S)j:mapped s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YhFv YhF4 s t j ->YbP s t j \/YUc s t.
Proof.
intros M Run W[Finish|(NC&pc&op&Pc&Fetch&NE&NS&Bytes)];[now left|right].
destruct(YmY s t j(proj1 M)Run W)as[Finish|(q&u&byte&k&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YkU _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=Ybk(Ya0 s)pc)in*.
assert(Early:~YrK en op)by exact NE.
assert(Short:~Yrz en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold YhF4 in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YFy YKO]in*;lia).
exact(Ygr3 op Launch Test).
Qed.
End Qbva.
Module Qbvb.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmH QY QBs Qby QbRD Qgq Qh5 Qn9 QcZ QZ FrameIterationWork Qba QbV QaF Qbx Qa1 Qh4 QbO Qcg QjN QwS Qjc Qa8 Qi1 QoS.
Import QbvA Qah Qac.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGT(s:S):Prop:=forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.
Lemma YhGU(s t:S):Yy t=Yy s ->YhGT s ->YhGT t.
Proof.
intros Eq Old;unfold YhGT,saved_mark,Yj.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.
Lemma YhGV(entry final t:S)child cr sp prev:w2n cr+104<=w2n child ->w2n sp<=w2n prev ->Yj entry cr 48=panSem.Word sp ->Yj entry cr 8=panSem.Word prev ->FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->Yd1 entry final child cr ->Yy t=Yy final ->YhGT t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(YhGU final t Back).
intros r R;rewrite C in R;injection R as<-;right.
change(w2n(theWord(Yj final cr 48))<=w2n(theWord(Yj final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->Yj final cr i=Yj entry cr i).
{ intros i B D;exact(Obs _(Y4Y child cr cr i Gap(or_introl eq_refl)B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End Qbvb.
Module Qbvc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU QAT Q2j QXf QQ Qkk QN Qae Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Definition YhGW {F}(s:state 64 F)ev:Prop:=forall top,Yo s top ->forall b len,Yev s ev b len ->24<=len/\w2n b+len<=w2n top.
Lemma YhGX {F}(s:state 64 F)ev tab k n o c size stride:Yj s ev 136=panSem.Word tab ->YmV s tab k n o c size stride ->YhGW s ev.
Proof.
intros Pub(keys&nodes&ord&pos&next&root&tag&cap& (_&Head&Lay&_) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)top Ptr b len(d&x&y&z&q&Sl&K0&N0&O0&C0&Bound&Low& -> &End).
rewrite Pub in Sl;injection Sl as<-.
destruct Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
rewrite(proj2 Ks)in K0;injection K0 as<-.
rewrite(proj2 Ns)in N0;injection N0 as<-.
rewrite(proj2 Os)in O0;injection O0 as<-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C0;injection C0 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Place as[(_&_&_&_&A&_)|(_&A&B&hp&H&U&_)].
- change(w2n Yz)with scratchStart in A;lia.
- unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Qbvc.
Module Qbvd.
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
Import QbvB Qbvc QwS QoS QfQ Qae Qkk QXR Qaq QY QAT QzS QT QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YhGY(s:state 64 HostMemory)ev rec tail:packets_ordered s((ev,rec)::tail) ->Ycu s ev rec ->YyC s tail ->YfAd s ev tail.
Proof.
intros(_&Order) (tab&ok&on&oo&oc&size&stride&Pub&R& (Lo&ON&NK&KT&_) &_)Tl
tab0 st Tab St Sm p r b len I Rel a(Base&Bound).
rewrite Pub in Tab;injection Tab as<-.
destruct(YfAc _ _ _ _ _ _ _ _ R)as(S8&SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst st.
destruct(Tl p r I)as(d&k&n&o&c&z&w&Pd&Rd&_).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&Hp&_&Limit) &_).
pose proof(YhGX s p d k n o c z w Pd Rd hp Hp b len Rel)as(_&End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yz)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold Yth;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
assert(Seg:Yev s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
pose proof(Order _ _(or_introl Seg)p r I b len(or_introl Rel))as Earlier.
unfold Yth;repeat split;left;lia.
Qed.
End Qbvd.
Module Qbve.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QSf QkF QbrD QbVu QbvB Qbvd QY Qh5 QfQ QbV QaF QbEP QbO QwS QbDP QXS QeN Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Definition YhGZ(t:S)ev rec:=exists l,YCH t ev rec l/\Yj t ev 88=panSem.Word l.
Lemma YhGa(start s t:S)ev rec tail root stack bs tx msg fence first:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yly s t ev rec ->YTj start t ->YrF t ->Yuh t ev rec tail ->parked_packets t tail ->Ycr t bs tx msg fence first((ev,rec)::tail) ->YhGZ t ev rec ->
(~YF t ev ->~YHF t/\
forall c r,YF t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->Ycu t c r/\YhGZ t c r) ->Yvp start t bs tx msg fence first/\
forall c r frames,YaM t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N(Obs&_&Route)Bank Order(Fp&Tl&Sep)Park Res Parent Child.
pose proof(YpA s t ev rec _ _(proj2(proj2 C))
(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(l&Place&Slot).
split.
+exact(YfYp start t ev rec tail l bs tx msg fence first Bank(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+intros c r frames(E&R&Chain).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;now left.
- assert(Diff:~YF t ev).
{ unfold YF in*;intro E;rewrite Et in E;injection E as<-.
destruct(YaN _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Child Diff)as(Empty&Ready).
destruct(Ready child fresh Et Ct)as(Full&l&Place&Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaM t child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(YfAT t ev rec tail Fp Tl)as All.
split.
+refine(YfYp start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All(YhGY t child fresh _(proj1(Order _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Park))).
destruct Res as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
*injection Pair as<- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
*exact(Kept p r I b len Rel).
+intros c r frames(E&R&Chain).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t child fresh _ Ch _ Chain)as Eq;injection Eq as<-;now right.
Qed.
End Qbve.
Module Qbvf.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QmH QbvB QbRD Qgq Qh5 Qn9 QcZ QZ FrameIterationWork Qba QbV QaF Qbx Qa1 Qh4 QbO Qcg QjN QwS Qac Qjc Qa8 Qi1 QoS.
Import QbrD QbVu QbY6 Qs5 QbvA.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbvC.
Import Parameters.
 
Lemma YhGb(s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh s ev rec tail ->YrF s ->Yly s t ev rec ->
(forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YF t ev ->~YHF t/\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->YrF t.
Proof.
intros C N Pack Old(Obs&_&Route)Cells Fresh.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(Y8b s t ev rec Fr(proj1 Pack)Cells)as Parent.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- intros e top rest(E&R&Chain).
destruct(YaN _ _ _ N)as(((_&Roof&_) &_&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YpA s t ev rec _ _(proj2(proj2 C))
(proj1(YpS _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypo s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YlC t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(YhFe s t ev rec tail root stack N Obs(proj2(Old ev rec tail C)))].
apply(YhFh s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
+injection Pair as<- <-;exact Parent.
+destruct(YlG _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y1X s t ev p r High Fp Above(Full p r I)).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro E;rewrite Et in E;injection E as<-;lia. }
refine(YhFl s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct(proj2(Fresh Diff)fresh Ct)NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End Qbvf.
Module Qbvg.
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
Import QXX QbrB QbrD QT QU Qd5 Qe5 Qgq Qqy Qe7 QaJ QZ QbD Qap QaF Qf1 QQ Qbk QaE QJ Qac Qa9Q Qil QN QGf Qat Qf9 Qgx Qbvb Qbve Qa5 QY QAw QbO.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Import QbrE QbVu Qbvf QbvB QbvC QwS QjN Q5S QfQ Qae Qs5 QbO QbV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qb0.
Definition Y42(t:S)ev rec:=YhGZ t ev rec/\ (YF t ev ->Yaz t ev rec) /\
(~YF t ev ->forall base stack tail,nested_frames base stack((ev,rec)::tail) ->YfFv(memory t)ev rec tail=true).
Definition Y1t(a y:S)ev:=forall p,Yed a ev p ->scratchStart<=w2n p ->memory y p=memory a p.
Definition YhGc(s t:S)ev rec:=Yly s t ev rec/\ Y42 t ev rec/\ Y1t s t ev/\ (~YF t ev ->~YHF t).
Definition YhGd(s t:S):Prop:=YrF t/\ forall ev rec tail,YaM s ev rec tail ->YhGc s t ev rec.
Theorem YhGe op main(start a out:S)ev rec tail root stack hp:YaM a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yuh a ev rec tail ->YrF a ->Yo a hp ->scratchStart<=w2n rec ->List.In op[240;241;242;244;245;250] ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(panSem.Return r),y) ->Yly a y ev rec/\Y42 y ev rec/\Y1t a y ev/\(~YF y ev ->~YHF y/\YhGT y)) ->
(forall h y exn,reached main start(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yq5 a y ev rec/\Y42 y ev rec/\Y1t a y ev) ->evaluate(YA,a)=(None,out) ->YrF out/\YhGc a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:Y42 out ev rec/\Y1t a out ev/\ (~YF out ev ->~YHF out/\YhGT out)).
{ destruct Aux as(Placed&Aux).
pose proof(Yh7k op main start a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R))
(fun h y ex V E R=>proj1(Failed h y ex V E R))Call)as Meter.
exact(conj(YhGb a out ev rec tail root stack C N Pack Old Meter(proj1 Aux) (proj2 Aux))
(conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YzH main start en z op _ _ rv(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y42(Yl z)ev rec/\Y1t a(Yl z)ev/\ (~YF(Yl z)ev ->~YHF(Yl z) /\YhGT(Yl z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(YzG main start en z op _ _ exn(Y9g op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:Yq5 a z ev rec/\Y42 z ev rec/\Y1t a z ev).
{ change(Yq5 a(Yl z)ev rec/\Y42(Yl z)ev rec/\Y1t a(Yl z)ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad& ((l&Pl&Slot) &Still&_) &Keep).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnS entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y42(Yl out)ev rec/\Y1t a(Yl out)ev/\ (~YF(Yl out)ev ->~YHF(Yl out) /\YhGT(Yl out))).
rewrite End;split.
{ change(Y42 u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold YF;rewrite Keys by(now left);exact Ez. }
intros _;exact(Y7o entry u ev rec err v Mz Fe Gap(Still Ez)Arg Exec). }
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Yds in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(YfAp a ev rec hp p(YeM a ev rec(proj1 Pack))Fe Hp Low Own).
+intros No;exfalso;apply No;change(YF u ev);unfold YF.
rewrite Keys by(now left);exact Ez.
Qed.
End Qbvg.
Module Qbvh.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Q8Y Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc Qb0 QbK Qe7 Qbk QbuD Qbvg QbVu QbvC QbvB Qbaj QbV QbO QwS Qae QeN Qes Qfa QjN Qbvb Qbve.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhGf lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->YrF x ->YUc(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybk(Ya0(dec_clock x))pc) ->reached YU(dec_clock x)YA en ->Yl en=Yl x ->List.In(w2n b)[240;241;242;244;245;250] ->YaM x ev rec tail ->Yad x ev ->reached YA en(Yi(YaA(w2n b)))h ->Yl h=Yl en ->evaluate(Yi(YaA(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y42 z ev rec/\Y1t en z ev/\(~YF z ev ->~YHF z/\YhGT z)) ->YhGd x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Old(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
assert(C:YaM x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(Yhq x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path(Yck head x Pr)))).
enough(Facts:YrF u/\YhGc en u ev rec).
{ split;[exact(YhFp u y End(proj1 Facts))|].
intros e2 r2 rest(E2&R2&_).
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
change(YhGc(Yl x)(Yl y)ev rec);rewrite End;exact(proj2 Facts). }
refine(YhGe(w2n b)YA en en u ev rec tail root stack hp(conj E(conj R(Yie x en ev rec _ eq_refl Spill)))Nest(proj1(proj2 Xe))
(YhFp x en eq_refl Old)Hp(YcE x ev rec Live)Bytes(reached_root _ _)Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;pose proof(YhE8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;pose proof(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl&Hot&_).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End Qbvh.
Module Qbvi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QbjT QbbN Q6P Qoc QbVq QbfG Qbaj QHf QblS Qbb5 Qbb6 Qyq QblU Qbli QblT Qbm4 QY QfQ QbV QaF QQ QXS QeN Qa8.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGg(s t:S)p:Prop:=Yj t p 88<>Yj s p 88 \/Yj t p 136<>Yj s p 136 \/
(exists tab i,Yj s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i) \/
(exists l i,Yj s p 88=panSem.Word l/\List.In i[0;16] /\Yj t l i<>Yj s l i).
Lemma YhGh(s t:S)p prev bs pl tx msg fence first:Ycr s bs tx msg fence first[(p,prev)] ->Ycu s p prev ->YjO s bs tx msg fence first p ->~YJb s p msg ->
(YgN5 t p msg ->cache_step s t pl bs msg) ->YJb t p msg ->YhGg s t p.
Proof.
intros Single Pk Log Clear Step Bad.
apply NNPP;intro No.
pose proof Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(L:Yj t p 88=Yj s p 88)by(apply NNPP;intro N;apply No;now left).
assert(T:Yj t p 136=Yj s p 136)by(apply NNPP;intro N;apply No;right;now left).
assert(D:forall i,List.In i[32;40;48;80] ->Yj t tab i=Yj s tab i).
{ intros i I;apply NNPP;intro N;apply No;right;right;left;exists tab,i;auto. }
assert(V:forall l i,Yj s p 88=panSem.Word l ->List.In i[0;16] ->Yj t l i=Yj s l i).
{ intros l i Sl I;apply NNPP;intro N;apply No;right;right;right;exists l,i;auto. }
destruct Bad as[Conflict|(l&Sl&Tiny)].
- destruct(Step Conflict)as(hp&ws&item&next&Ptr&Live&Loc&Carry&New).
refine(Ygss s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc(fun C=>Clear(or_introl C))Carry New _ Conflict).
intros b len[Seg|(l&cap&Sl&Data&Size&Rest)].
+left;exact(YBY s t p tab b len Name T D Seg).
+right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.
Definition YhGi(s t:S)pl bs p:Prop:=YgxP s t pl bs \/YhGg s t p \/
(~YF s p/\forall r,~Yxt s r p).
Theorem YhGj start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb p:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yvp start s bs tx msg fence first ->YUb bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YxB s msg ->YJb t p msg ->YhGi s t pl bs p.
Proof.
intros EqWs Cs(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read((Logs&_) &Clean&Capacity)Clear Loss.
destruct(classic(YgxP s t pl bs))as[Change|No];[now left|right].
assert(Step:YgN5 t p msg ->cache_step s t pl bs msg).
{ intros(w&next&_&_&_&_&New&_).
destruct Cs as(ws&item&_&_&PW&Placed&Loc& (Cache&_) &_).
pose proof Cache as(hp&Ptr&_&_&_&K& (_&At) &_&Base&_).
pose proof New as(_&_&_&_&_&Kw&_).
rewrite EqWs,K in Kw;injection Kw as<-.
destruct Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
unfold Yj in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(YgxO s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:YaM s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l&_& (Active&Tf&_) &_) &_).
destruct(Chain e top tail C)as(owns&T&R).
destruct(classic(YF s p))as[A|Not].
- left;unfold YF in Act,A;rewrite Act in A;injection A as<-.
refine(YhGh s t e top bs pl tx msg fence first _ Active(Logs e Act)_ Step Loss).
+exists owns;split;[exact T|];intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=top);now left.
+intros[Bad|(v&V&Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_&_&_&_&_&_&_&_&_&_& (u&d&_&_&Sl& (D&_) &_) &_).
rewrite V in Sl;injection Sl as<-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,Yxt s r p))as[(r&Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev&rec&fs& (A&B&Ch) &Edge).
unfold YF in Act;rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(YlC s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(YgYS root stack e top fs r p N Edge)as(prev&I&_).
refine(YhGh s t p prev bs pl tx msg fence first _(Tf p prev I)
(proj2(proj2(proj1(Read r p Park)))) (Clear r p Park)Step Loss).
exists owns;split;[exact T|];intros q v[E|[]];injection E as<- <-;apply R with(r:=prev);now right.
Qed.
Lemma YhGk(start a y:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:mapped a ->YUc(dec_clock a)y ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yvp start a bs tx msg fence first ->YUb bs tx msg fence first a ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB a bs pl rows n bo arr tx log buf address msg fence first lo ->YxB a msg ->Yxt y r0 p ->YJb y p msg ->Yx6(dec_clock a)y(fun _ h t _=>Yxt t r0 p/\YJb t p msg/\YXf h t pl bs msg r0 p/\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhGi a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(Ygy3 start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Res Saved Clear Edge Loss)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr& (Park&Damage&Writer&Eq) &Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj(conj Park(conj Damage(conj Writer(conj Eq _))))Suffix))))))))).
refine(YhGj start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End Qbvi.
Module Qbvj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmH Qbvi Qbb5 Qbb6 Qbli Qbcq QY QZ Qap QfQ QbV QbO Qa8 QoS.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGl(s t:S)p:Prop:=Yj t p 136<>Yj s p 136 \/exists tab i,Yj s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i.
Lemma YhGm(s t:S)ev p prev:Ypo s t ev ->YH p ->w2n ev+280<=w2n prev ->Ycu s p prev ->~YhGg s t p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u&i&U&I&Bad)|(u&i&U&I&Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
Qed.
Lemma YhGn(s t:S)ev rec tail root stack child next r p pl bs:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->YaM t child next((ev,rec)::tail) ->YAI s t ev rec ->Yxt t r p ->YhGi s t pl bs p ->YgxP s t pl bs \/ (r=next/\p=ev/\YhGl s t ev).
Proof.
intros C N Full(Act&Cur&Spill) (Hi&_&Log&Slots)
(ch&cr&rest& (A&B&Sp) &Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(YlC t child next _ Spill _ Sp)as Same;injection Same as<-.
destruct Edge as[Eq|Older].
- injection Eq as<- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l&i&L&I&Lost)]]]|(No&_)].
+exfalso;apply Bad;apply Slots;now left.
+now left.
+now right.
+exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+exact(False_rect _(No(proj1 C))).
- exfalso;destruct Damage as[Change|(_&No)].
+destruct(YgYS root stack ev rec tail r p N Older)as(prev&I&_).
destruct(YlG _ _ _ _ _ N p prev I)as(Gap&Fr).
exact(YhGm s t ev p prev Hi Fr Gap(Full p prev I)Change).
+apply(No r);exists ev,rec,tail;auto.
Qed.
End Qbvj.
Module Qbvk.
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
Import Qbd9 Qbct Qbd7 QY Qk5 Qa2 Qb0 Qcx QcZ QZ QbD Qap QaF QV7 QtM QQ QiZ Qgp Qo1 Qab Qbl Qpa Qj4 QJ Qac Qah QiW Qkl Qaa QN QG Qks QQ1 Qau Qbvb QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGo input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Ymd s ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhGT t/\~YF t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ygdh s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(Q:YiC entry msg).
{ exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeP input ctxt s0 k entry final child cr msg out D(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhGV entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YF in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yq in H by lia;lia.
Qed.
Lemma YhGp input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Ymd s ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(YhGo input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End Qbvk.
Module Qbvl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbXw Qbvj QbY7 QbXy Qes QZ QbO Qs5 Qah QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGq(s pre en t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yy pre=Yy en ->
(forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory en a) ->~YhGl s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Packet:forall a,Yed s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y6j s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls&_&Cell).
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab&k&nod&ord&cap&size&stride&Tab&_&
(A&B&C&D&E) &_&Above&_).
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,Yed s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->scratchStart<=w2n a ->memory t a=memory s a).
{ intros a Own Low High F.
rewrite(Upper a Low),<-(f_equal fst Data:memory pre=memory en);[exact(Packet a Own F)|].
intros i I Eq;subst a;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;cbn in I;lia).
cbn in I;lia. }
intros[Lost|(u&i&U&I&Lost)].
- apply Lost;apply Keep.
+left;exists tab;split;[exact Tab|right;now left].
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Tab in U;injection U as<-.
assert(Small:i<=80)by(cbn in I;lia).
assert(Off:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply Lost;apply Keep;try lia.
left;exists tab;split;[exact Tab|right;right;left;lia].
Qed.
End Qbvl.
Module Qbvm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QcI Qbd8 QbfG QbY7 Qyq QblU QblT Qbcq Qb0 QbV QaF QjN Qah QXS Qa8.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGr(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yvp start s bs tx msg fence first ->YUb bs tx msg fence first s ->YxB s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaz s ev rec ->Yaz pre ev rec ->YAI s pre ev rec ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yy pre=Yy t ->memaddrs t=memaddrs pre ->be t=be pre ->YxB t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_) ((Et&Ct&_) &_)Up(_&_&Cache)Eq D B r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaM s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Y6M s pre ev rec tail root stack Cs N Up)as U.
pose proof(Yie pre t ev rec _(eq_sym Mem)U)as V.
pose proof(YlC t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
pose proof(Yqc pre t ws item(proj1(Cache ws item kb Prefix)) (eq_sym Eq)D B)as New.
refine(Ygwv s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _(Chain ev rec tail Cs)Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite<-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End Qbvm.
Module Qbvn.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJg QY Qb0 QbO Qzh Qa8 QAw.
Open Scope N_scope.
Import ListNotations.
Lemma YhGs {F} (s t:state 64 F)ev rec tail base stack:nested_frames base stack((ev,rec)::tail) ->Yaz s ev rec ->Yiw s ev ->
(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->YfFv(memory t)ev rec tail=true.
Proof.
intros Nest((E&_&_&b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&_) &
(b' &c' &ptr&B' &C' &_&Bound&Side) &_)Fits Keep.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold Yiw,Ybj in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite<-(Keep 8 ltac:(cbn;auto))in B.
rewrite<-(Keep 16 ltac:(cbn;auto))in H.
rewrite<-(Keep 232 ltac:(cbn;auto))in C.
unfold YfFv;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(Ye1H t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(Yj t ev 8)));rewrite B;exact Floor.
Qed.
End Qbvn.
Module Qbvo.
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
Import QkL Qjp QCV QbNr QbY6 QfM Q6P QbRc QNO QbXy Qyq Qar Qes Qr8 QbQG Qn9 QZ Qap QaF QaD Qgv QbO Qbk Qs5 QeN QaR QN QbXw Qd2 Q0E.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import Qae Qbvg QbY7 QbVu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhGt:YrS pre t ev ->Y1t s t ev/\YF t ev.
Proof.
intros Tail.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1 Ok rec x Fr Gap Cls Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhGu:
(forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y1t s t ev.
Proof.
intros Upper q Own High.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
destruct(Y6j s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
rewrite Upper by(first[exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End Qbvo.
Module Qbvp.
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
Import QkL Qjp QCV QbNr QbY6 QfM Q6P QbRc QNO QbXy Qyq Qar Qes Qr8 QbQG Qn9 QZ Qap QaF QaD Qgv QbO Qbk Qs5 QeN QaR QN QbXw Qd2 Q0E Qbvn Qzh Qb0.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import Qae Qbvg QbY7 QbVu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QY QSf QkJ Qbve QLP.
Lemma YhGv(s t:S)ev rec tail l:YH ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s ->
(forall a,Yex ev rec a ->YeF ev rec a ->
(forall i,List.In i YjD ->a<>(ev+n2w i)%w) ->cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->Y1t s t ev ->Y42 t ev rec.
Proof.
intros Fr Gap(Stack& (Full&_) &Pl&L)Watch Keep.
destruct Fr as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab&keys&nodes&ord&cap&size&stride&Name&_&
(Ord&Node&Keys&Low&_) & (log&data&count&lim&Log&_&_&Fit&_) &Bound&Before&_).
rewrite L in Log;injection Log as<-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:Yj t ev 88=panSem.Word l).
{ unfold Yj;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold Yex,YlY,YL1;repeat split;try lia;try(apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold YjD in I;cbn[List.In]in I;intuition lia.
- split;[exact Stack|split;[|reflexivity]].
intros base c Bb Cc;specialize(Pl base c Bb Cc);lia. }
split.
2:{ pose proof(proj1(Window l H ltac:(lia)))as Live;split;[intros _;exact Live|intro No;exfalso;exact(No(proj1(proj1 Live)))]. }
exists l;split;[|exact Slot].
intros base c Bb Cc.
destruct(Window l H ltac:(lia))as(((_&_&_&b&height&limit&fp&top&W&_&V&_&Size&_) &
(bb&cc&sp&B0&C0&_&_&Side) &_) &_).
rewrite Bb in B0,W;rewrite Cc in C0,V;injection B0 as<-;injection W as<-;injection C0 as<-;injection V as<-.
destruct Side as[Below|Above];[right;lia|].
destruct(N.le_gt_cases(w2n base) (w2n l+16))as[In|After].
- pose proof(proj1(proj2(Window base Above ltac:(lia)))base c Bb Cc);lia.
- assert(F:w2n(l+n2w 16)%w=w2n l+16)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1(proj2(Window(l+n2w 16)%w ltac:(lia)ltac:(lia)))base c Bb Cc);lia.
Qed.
Import Qbvo Qa5.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhGw:YrS pre t ev ->Y42 t ev rec.
Proof.
intros Tail.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
refine(YhGv s t ev rec tail l Fr Gap X _(proj1(YhGt s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away(proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.
Lemma YhGx:Yaz pre ev rec ->Yiw pre ev ->
~YF t ev ->
(forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y42 t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Mid:Y1t s pre ev).
{ intros q Own High.
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
destruct(Y6j s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(YhGv s pre ev rec tail l Fr Gap X(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell))Mid)as((v&P&V) &_).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yj t ev i=Yj pre ev i).
{ intros i B A D E;unfold Yj;apply Upper.
- destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(Qbvn.YhGs pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End Qbvp.
Module Qbvq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbY4 QbXy Q8y QEr QTF QbVu QbXx QbVz QT QU QaJ Qap QaF Qf1 QbG QaN QQ QbS QjI Qbk Qab Qai QaE Qpa QbES QJ Qac Qah Qk7 Qil Qaa QN QG Qat Qks QBP Qbvb Qbvp Qbve Qzh.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbvo Qbvg Qbvk QbY7 QbXw Qb0 QbO Qae Qes Qbe0 Qaj QZ Qau Qgv Qs5.
Lemma YhGy input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(YdM(Yi f),h)=(rr,pre) ->YaX rr ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall pre,evaluate(YdM(Yi f),h)=(None,pre) ->Yiw pre ev) ->evaluate(Yi f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y42 t ev rec/\Y1t s t ev/\(~YF t ev ->~YHF t/\YhGT t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(YdM(Yi f),h)=(rr,pre) ->YaX rr ->Yy pre=Yy en ->Yaz en ev rec).
{ intros pre en rr Pre L Data.
apply(Yep pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qs5.Yed s ev(ev+n2w 88)%w)as Own.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y6j s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(YdM(Yi f),h)=(rr,pre) ->YaX rr ->YrS pre t ev ->Y42 t ev rec/\Y1t s t ev/\(~YF t ev ->~YHF t/\YhGT t)).
{ intros pre rr Pre L Tail.
destruct(YhGt s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhGw s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yi f)h Ybo en ->evaluate(Ybo,en)=(rr,mid) ->Y8 en).
{ intros en mid rr R Eval.
pose proof(Ya6 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target Yhd[] (Yi f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value& ->)|(exn& ->)].
- destruct(YfSq op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(YgSh h pre en mid post fin t f ev flag value Mh Prefix Data R(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(Yn _ _ _ _ _ _ Hit R)as Reach.
split.
+refine(YhGx s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix)_ _).
{ unfold YF;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(YhGo input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhGp input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
+split.
*refine(YhGu s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhGp input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
*intros _;split;[|exact(YhGU mid t(f_equal(@Yy _)Eq) (proj1(YhGo input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgNc input ctxt s0 k en mid ev rec[]D Reach A Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q)E(YgNY t mid(f_equal(@Yy _)Eq)Bad)).
intros a I;inversion I.
- destruct(YfSr op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre&en&mid&Prefix&Data&R&Q&E&F)].
+exact(Reject t _ Early eq_refl(YYE t ev)).
+pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A&Cur&Empty&_).
exact(Reject pre None Prefix Logic.I(YgSn h pre en mid t f ev exn Mh Prefix Data R A Empty(Ga en mid _ R E)E F)).
Qed.
End Qbvq.
Module Qbvr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxl Q55 QbjO QDN Qyq Qar QaD Qae.
Open Scope N_scope.
Lemma YhGz {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After(hp&stop&Frame&Keys&Hi) (ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_&_&_&top&_&_&_& (Ht&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yo in H,Ht;rewrite H in Ht;injection Ht as<-.
apply(Yhe x y ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(Ygsl x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(YwG x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End Qbvr.
Module Qbvs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q1z QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhH0 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(YgaA input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(YgyY address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After(Yep x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qbvs.
Module Qbvt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QblG QOZ QIy QbbF QSP QbXu QyR QY QT Qot Qd2 Qcx QZ Qap QaG QbU QaF QbK Qgv Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab QDM Qao Qbu Qah Qby Qkx Qk7 Qzh QN Qam Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Lemma YhH1(x z:state 64 F)dst val r:Yvv[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Yiw x ev ->Yiw z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
apply(YZv x z ev Fits);intros j J;unfold Yj;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiw x ev).
Lemma entry_transfer:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yln x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YVx o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypo;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.
Theorem YhH2(e:state 64 F)stmt bnd extra special suffix:Yj9 special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Yd0 stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(YZv x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YAp _ e Inv T0 _(Yo1 _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix&W) &Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcH f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgYx _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(YZv x z ev Fits);intros i I;unfold Yj.
apply(YeT4 x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(YgwE x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(YZv x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros i I;rewrite<- (W i I);unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgZY ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNt o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YpH q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as((Ix&W0) &Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(YhH1 x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl Fits). }
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfyz x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YhH3(e y:state 64 F)stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\
Yj9 special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(YgwF e y key sh es tail ev rec Entry M Fr St entry_transfer _(YhH2 e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es M(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YvA stmt e ev rec M Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgYx stmt e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
Theorem YhH4(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydx Yh4 f=true ->YN site f args ->YcF(YdM(Yi f0))e Inv site f args) ->Entry e ->evaluate(YdM(Yi f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YhH3 e y _ YwA(fun _=>false)YpH _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qbvt.
Module Qbvu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QblG Q1z Qo3 QY QT Qkh Qfa Qb0 Qh7 Qan QZ Qap QbK Qaj Qye QaU Qyh QQ Qa6 Qfq Qi2 Qab Qai Qao QJ Qk7 Qzh Qaa QN QbGP QG Qam Qau.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhH5(x z:S)ev:YH ev ->Yiw x ev ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->Yiw z ev.
Proof.
intros(L&H&_)Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(YZv x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhH6(start x z:S)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yiw x ev ->Yiw z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros Fits;apply(YZv x z ev Fits);intros i I;unfold Yj;apply Hz.
all:pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;try(intro Eq;apply(f_equal w2n)in Eq);rewrite ?Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhH7 input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->YH ev ->Yiw x ev ->Yiw z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
intros(_&H&_)Fits;apply(YZv x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfep input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbvu.
Module Qbvv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbXz QbY0 QTS QbmK Qyq Qo3 Qar QT Qh7 Qap QbK Qye QaD QaU Qgv Qsi Qk3 QQ Qi2 Qao QJ QN QG Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Section Writers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhH8(x t:S)ev rec addr site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec addr ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YjS x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:Ywp x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(YXc start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_&_&Data).
apply(Ygyp start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
pose proof LayoutX as(_&_&_&_&_&_&_& (_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_) &_).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.
Lemma YhH9(x z:S)ev rec a args p ls rt r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->Yad x ev ->Y8 x ->cellP x ev rec a(memory x a) ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YFh(set_locals ls(dec_clock x))ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:YuH x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y4q x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_&Data&_) &_).
apply(Ygyp start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body). }
intros ws Low Top.
exact(Ygyq en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M(proj1(proj1(proj1 Cell)))Fr(YOb x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)Arg Body Low Top).
Qed.
End Writers.
End Qbvv.
Module Qbvw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QblG Qbvr QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv Qbvs QIy Q37 QbmH QNO Qbvt Qbvu QbXz QbY0 QTS QSP Qbvv Qyq QbVo QbYD Qar QY QT Qkh QYF QEB Qb0 Qan Qap QbU QbK Qaj QaD Qgv QpP QdE Qk3 QQ Qa6 Qfb Qfq Qab Qai Qao QJ Qac Qah Qk7 Qzh Qaa QN QG Qaz QAs Qam QEs QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHA start h pre f0 ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z) /\(Yiw x ev ->Yiw z ev)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yiw pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec) /\Yiw pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhH4 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->Yiw z ev ->
(((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec) /\Yiw z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhH6 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z') /\(Yiw y ev ->Yiw z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhH5 x z ev Fr Fit High). }
3:{ exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z/\Yiw z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y/\Yiw y ev)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(YZv u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhH5 u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(conj(Pass(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma YhHB input ctxt s0 k sys lower h pre f0 ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yiw pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygdm s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhHA start h pre f0 ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(YhH0 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R&L).
refine(conj R(conj L _)).
exact(YhH7 input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
End Qbvw.
Module Qbvx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QcI Qbd9 Qbd8 Qbcu Qbvi Qr3 QbcV Q5T Qoc Q1z QbYH QbcX Qbvj QbmZ Qbcv Qbcw Qbvk QbfN QIy Q37 QbY7 Q8O Qbb5 Qbvl QTS Qyq QbVo Qbm3 QblT Qbvm Qbcq Qbd5 Qdb Qar QY QT Qb0 Qan QaJ FrameIterationWork Qbg QbV QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab QjN Qai Qpa QJ Qac Qah Qk7 QXS Qaa QN QG Qaz Qks Qau.
Import Qbvq Qbvg QbVu QbS Qbvb Qbve Qbvw Q8Y Qea.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhHC input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YeA bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YU(dec_clock x)YA d ->Yl d=Yl x ->
(op=244 \/op=250) ->reached YA d(Yi(YaA op))h ->Yl h=Yl d ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yi(YaA op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y42 t ev cont/\Y1t d t ev/\(~YF t ev ->~YHF t/\YhGT t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y42 t ev rec/\Y1t(Yl d)t ev/\(~YF t ev ->~YHF t/\YhGT t));rewrite Frame.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhGy input ctxt s0 k lower(dec_clock x)h t(YaA op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P(Yn _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qbvw.YhHB(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre(YaA op)ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec
Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder(proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgTW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgTG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(YaA op)pre r _ eq_refl(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qbvx.
Module Qbvy.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc Qb0 QbK Qe7 Qbk QbuD Qbvg QbVu QbvC QbvB Qbaj QbV QbO QwS Qae QeN Qes Qfa QjN Qbvh Qbvx Qbvb Qbve Q8Y.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHD lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->YrF x ->YUc(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybk(Ya0(dec_clock x))pc) ->reached YU(dec_clock x)YA en ->Yl en=Yl x ->List.In(w2n b)[240;241;242;245] ->YaM x ev rec tail ->Yad x ev ->reached YA en(Yi(YaA(w2n b)))h ->Yl h=Yl en ->evaluate(Yi(YaA(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y42 z ev rec/\Y1t en z ev/\(~YF z ev ->~YHF z/\YhGT z)) ->YhGd x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhGf start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhHC bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Quiet Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qbvy.
Module Qbvz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam QbcY Q1z Qap Qx7 Qbp.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHE address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(Ygcd input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(YgyY address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After(Yep x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qbvz.
Module Qbw0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV Q1z QbbY QRi QbfI QbfU Qee QIy Qbbu QPD QTS Qyq Qar Qx7 QY QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj QaD QgB Qgv Qk3 QQ Qa6 QSw Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QbfV Qblt Qhe QbmT Qxl QfM Qblo Qjp QaV Qm5 QEP Qjh QbNG Qb8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhHF input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(Ygk8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_& ((Rz&Cz) &_) &_) &_).
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof LiveX as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:Yre x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
destruct Names as[->| ->].
- destruct(Ygk6 bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd6 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxZ input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Ylf en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygxg input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YgzC ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qbw0.
Module Qbw1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QblG QbXv QIy Qbvt QbYI QPD QSP Qx7 QY QT Qd2 QZ Qap QbU Qbp QbK QUH QEe QQ QjI Qab Q4s Qao Qbu Qzh QN Qam Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiw x ev).
Theorem YhHG(e y:state 64 F)f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->YcF(before_mark Yb0(Yi f0))e Inv site f args) ->Entry e ->evaluate(before_mark Yb0(Yi f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YhH3 o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgTa extra YgTZ _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold YgTa in B;apply andb_true_iff in B as[B Ne].
unfold YNy,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args _[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At((Ix&W) &Fits)En Body Flow.
split;[split|].
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
all:(pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;destruct En as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->;destruct state_charge_writes_checked as(A&K&Fw);pose proof(YGH(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep).
2:{ apply(YZv x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia. }
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgZY ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qbw1.
Module Qbw2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QblG Qbvr Qxo Qbvz QbbE Qbw0 QbW5 Q1z QbbY Qbw1 QbcY QRi Q7T QbcQ Q55 QbfV Qee QIy Q37 QbmH QNO Qbky Qbvu QbXz QbY0 QTS QSP Qbvv Qyq QbVo Qar Qx7 QY QT Qkh QYF QEB Qfa Qb0 Qan QZ Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qgv QpP QdE Qk3 Qyh QQ Qa6 Qfb Qfq Qab Qai Qao QJ Qac Qah Qzh Qaa QN QbGP QG Qaz QAs Qam QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YhHH input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->YH ev ->Yiw x ev ->Yiw z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
intros(_&H&_)Fits;apply(YZv x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfep input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhHI input ctxt s0 k sys lower h pre op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcB bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\Yiw pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhHE address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygk8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec) /\Yiw pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhHG s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yiw z ev ->
(((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec) /\Yiw z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhH6 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z') /\(Yiw y ev ->Yiw z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R&L).
refine(conj R(conj L _)).
exact(YhHH input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)| |].
2:{ apply(YZv x z ev Fit);intros off Bound.
exact(proj2(proj2(Ygvc off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(YhHF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhH5 x z ev Fr Fit High). }
3:{ exact(YhH9 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z/\Yiw z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y/\Yiw y ev)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(YZv u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(YYB start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhGz start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhH5 u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(conj(Pass(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbw2.
Module Qbw3.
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
Import QQF Qbct QbfQ QbfT QbfS Qbd7 QY QT Qk5 Qa2 Qb0 Qcx QcZ QZ QbD Qap QjW Qbg QaF QtM QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai Qbl QJ Qac Qah QiW Qkl Qaa QN QG Qxv Qks Qae Qau Qbvb QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHJ input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YAb s ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhGT t/\~YF t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ygdh s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yyw entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygk4 input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhGV entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YF in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yq in H by lia;lia.
Qed.
Lemma YhHK input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YAb s ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
exact(proj2(proj2(YhHJ input ctxt s0 k lower s t ev rec D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run))).
Qed.
End Qbw3.
Module Qbw4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhe QPh QbW0 QbfQ Qee QCu QY QT Qci QcR QaJ QaF Qvc QbS Qbk Qai QdG QAZ Qaf QJ Qaa QN QG Qks QbVz.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YhHL input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo s ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),u) ->lower<=clock u ->YAb s ->~YgNa s.
Proof.
intros D start U P Site Run Time Rows(en&msg&Context0).
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(Yn _ _ _ _ _ _ Path Local)as Nested.
pose proof(Yn _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:YF en child)by(unfold YF;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yj en child 112=Word msg)by(unfold Yj;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
(Tables&Ix&Fld&Links) &Log&From&To&A&B).
pose proof(Yse s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yca s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxy s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send&Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(Ygiw input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Whole Cut Ev Fr Ptr Live(eq_trans Jr Log)
(eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv)
(Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_&_&Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _(YP _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yi guestFn_move_ether)by(rewrite(Qci.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(Yn _ _ _ _ _ _ Move Hit)as Read.
exact(Yfvi input ctxt s0 k en w y rv a lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Order Exit).
Qed.
End Qbw4.
Module Qbw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbY4 QbXy Q8y QEr QTF QbVu QbXx QbVz QT QU QaJ Qap QaF Qf1 QbG QaN QQ QbS QjI Qbk Qab Qai QaE Qpa QbES QJ Qac Qah Qk7 Qil Qaa QN QG Qat Qks QBP Qbvb Qbvp Qbve Qzh.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbvo Qbvg Qbvk QbY7 QbXw Qb0 QbO Qae Qes Qbe0 Qaj QZ Qau Qgv Qs5.
Import Qbdr Q7E Qbw3 Qbw4 QbjM QbfQ Qx7 Qbp QaN Qbdp.
Lemma YhHM input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path Yb0 target u(Yi f)h ->reached(Yi f)h Ybo en ->Yy en=Yy u ->YEx u en ->YAb en) ->
(forall pre,evaluate(before_mark Yb0(Yi f),h)=(None,pre) ->Yiw pre ev) ->evaluate(Yi f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y42 t ev rec/\Y1t s t ev/\(~YF t ev ->~YHF t/\YhGT t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready Rows RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->Yy pre=Yy en ->Yaz en ev rec).
{ intros pre en rr Pre L Data.
apply(Yep pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qs5.Yed s ev(ev+n2w 88)%w)as Own.
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y6j s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb0(Yi f),h)=(rr,pre) ->YaX rr ->YrS pre t ev ->Y42 t ev rec/\Y1t s t ev/\(~YF t ev ->~YHF t/\YhGT t)).
{ intros pre rr Pre L Tail.
destruct(YhGt s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhGw s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yi f)h Ybo en ->evaluate(Ybo,en)=(rr,mid) ->Y8 en).
{ intros en mid rr R Eval.
pose proof(Ya6 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Ygg2 h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(YYE t ev)). }
destruct(classic(YrS pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yi f)h Ybo en ->Y8 en).
{ intros en Here;destruct(evaluate(Ybo,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(YggH f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
split.
- refine(YhGx s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I) (Stack pre pre None Run Logic.I eq_refl) (RoomFit pre Run)_ _).
{ unfold YF;rewrite(f_equal globals Back:globals t=globals mid);exact(proj1(proj2(YhHJ input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhHK input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
- split.
+refine(YhGu s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhHK input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
+intros _;split;[|exact(YhGU mid t(f_equal(@Yy _)Back) (proj1(YhHJ input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgNb input ctxt s0 k en mid ev rec[]D Root Act Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _))
(or_intror(YhHL input ctxt s0 k lower en mid D U P Root Call Le Live))Call(YgNY t mid(f_equal(@Yy _)Back)Bad)).
intros a I;inversion I.
Qed.
End Qbw5.
Module Qbw6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbdI Qoc QbdG Q1z QbbY QRi QbdF Q8Y QbfW QbfN QbfU QbY7 Q8O Qyq QbVo Qbm3 QblT Qbvm Qbd5 Qdb Qar Qx7 QY QT Qan QaJ FrameIterationWork Qbp QaF Qf1 Qaj Qwo QaD QoT Qbn Qk3 QQ QbO Qab Qai QJ Qac Qah QXS Qaa QN QG Qaz Qea Qau.
Import Qbvb Qbve Qbw2.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbw5 Qbvg QbVu Qbta QbS.
Lemma YhHN input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y8 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb1 x tx ->YeA bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YU(dec_clock x)YA d ->Yl d=Yl x ->
(op=241 \/op=242) ->reached YA d(Yi(YaA op))h ->Yl h=Yl d ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yi(YaA op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y42 t ev cont/\Y1t d t ev/\(~YF t ev ->~YHF t/\YhGT t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old
d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(Yjj start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfw input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YNW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qk3.YjS(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Yj4 bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y42 t ev rec/\Y1t(Yl d)t ev/\(~YF t ev ->~YHF t/\YhGT t));rewrite Frame.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhHM input ctxt s0 k lower(dec_clock x)h t(YaA op)ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P(Yn _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ _ Run Flow0).
3:{ intros pre Exec. exact(proj2(Qbw2.YhHI(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec Before After
Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygei(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygk7(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygef(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yged(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(Yga9(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhCk(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qbw6.
Module Qbw7.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Q8Y Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc Qb0 QbK Qe7 Qbk QbuD Qbvg QbVu QbvC QbvB Qbaj QbV QbO QwS Qae QeN Qes Qfa QjN Qbvy Qbw6 Qbvb Qbve.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHO lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->YrF x ->YUc(dec_clock x)y ->
(forall en(b:word 8)h z r ev rec tail,
(exists pc,en=Ybk(Ya0(dec_clock x))pc) ->reached YU(dec_clock x)YA en ->Yl en=Yl x ->List.In(w2n b)[240;245] ->YaM x ev rec tail ->Yad x ev ->reached YA en(Yi(YaA(w2n b)))h ->Yl h=Yl en ->evaluate(Yi(YaA(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y42 z ev rec/\Y1t en z ev/\(~YF z ev ->~YHF z/\YhGT z)) ->YhGd x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhHD start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhHN bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Value Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qbw7.
Module Qbw8.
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
Import QmH Q0m Qhe QblE Qbea QblI QblF QblH Qbk4 QO1 Qbet QblJ QCd Qee QIy Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QFy QaD QQ Qa6 Qab Qai QAn QJ Qac Qaa Qm3 QN QkC QdC QG Qaz Qbf Qzh QHs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHP input ctxt initial k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(YA,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp m v,reached YA d YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
Yl t=Yl last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
Yaz s ev rec/\Yaz a ev rec/\
((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yiw pre ev) ->Yiw a ev) /\
record_words s a rec/\Ypo s a ev/\
Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\
Ygty s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YgwI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&At&Next&Flow&Run&Cm&Kind&Ca&Mark&_&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&FitA&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At Next)as Reach.
pose proof(Yn _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygii en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(Yghz en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor(Yjj boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,m,v.
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Ca]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
split;[exact Orig|split;[exact Stack|split;[exact FitA|]]].
refine((conj Saved(conj Above(conj(conj Watch Step)_)))).
exact(YgwJ input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qbw8.
Module Qbw9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QblE Qbvi QbXw QbXy Qes QZ QbO Qs5 QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHQ(s a t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->~YhGg s t ev.
Proof.
intros Nest X Hp Hi(Watch&_)Upper.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:forall q,Yed s ev q ->scratchStart<=w2n q ->memory t q=memory s q).
{ intros q Own Floor.
destruct(Y6j s root stack ev rec tail l hp q Nest X Hp Hi Own Floor)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi q Own Floor)as(_&Hand&_&Low&_).
rewrite Upper by exact Low.
exact(proj2(proj2(proj2(Watch q Cls Away Hand Cell)))). }
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) &
(v&d&n0&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros[Log|[Del|[(u&i&U&I&Lost)|(x&i&V&I&Lost)]]].
- apply Log;apply Keep;[left;exists tab;split;[exact Name|now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Del;apply Keep;[left;exists tab;split;[exact Name|right;now left]|].
rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Name in U;injection U as<-.
assert(Sm:i<88)by(cbn in I;intuition lia).
apply Lost;apply Keep;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Slot in V;injection V as<-.
apply Lost;apply Keep;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbw9.
Module QbwA.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmH QblE Qbw9 Qbvi QfM Q6P Qbvj Qbmo QbfG QIy Qbb6 Qblo Qyq QblT Qh5 Qb0 QcZ QZ QbV QaF QbO QXS Qa8 Qi1 QoS Qb8 QcI Qbk4.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHR(start s a z t:S)ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb:Yvp start s bs tx msg fence first ->YUb bs tx msg fence first s ->YxB s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaz s ev rec ->record_words s a rec ->Ypo s a ev ->Ygw9 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb ->
(forall q,w2n rec<=w2n q ->memory t q=memory a q) ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->YiM t cr ev rec(n2w 2)m ->Ygty s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(forall ws item,YaC s ws item ->Yba start ws ->w2n pl+64<=w2n ws ->w2n ws+40<=w2n bs ->Yre z t ws bs) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YxB t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Keep Above Packet Upper Et Ct Link LayoutZ Band World Good
r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&Work&PL&Placed&Loc&Prefix&Sep&Rows).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaM s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(YpA s t ev rec _ _ Spill(proj1(YpS _ _ _ _ _ N)))as Trans.
destruct(YaN _ _ _ N)as((_&Gap&_) &_).
assert(AboveAll:Ypo s t ev).
{ intros q I;rewrite Upper by lia;exact(Above q I). }
assert(V:spill_chain t child cr((child,cr)::(ev,rec)::tail)).
{ refine(spill_child _ _ _ ev rec(n2w 2)m _ ltac:(discriminate)Link _).
apply Trans;intros q([(i&Small& ->)|Hi] &Away).
- rewrite Upper by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(Keep i ltac:(lia)).
- exact(AboveAll q Hi). }
pose proof(YlC t child cr _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((l&X) &_).
pose proof X as(_& (_&Tf&_) &_).
pose proof(proj1 Prefix)as(hp&Hp&_&Limit&_).
assert(Stable:~YhGg s t ev).
{ exact(YhHQ s a t ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb N X Hp Limit Packet Upper). }
destruct(YhGj start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|Damage].
- destruct(LayoutZ ws item labels Placed Sep Rows Prefix)as(_&End).
refine(Ygzk s z t ws item pl bs(proj1 Prefix) (proj1 End) (Band ws item(proj1 Prefix)Work PL _)Change).
destruct Change as(w&q&Other&_&Small&Fit&_).
destruct(live_cache_unique s ws item w q(proj1 Prefix)Other)as(-> & ->);lia.
- destruct Edge as[Eq|Older].
+injection Eq as<- <-;destruct Damage as[Bad|(No&_)];[exact(Stable Bad)|exact(No A)].
+destruct Damage as[Diff|(_&No)].
*destruct(YgYS root stack ev rec tail r p N Older)as(prev&I&_).
destruct(YlG _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhGm s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
*apply(No r);exists ev,rec,tail;auto.
Qed.
End QbwA.
Module QbwB.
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
Import Qij QFa Q0m Qbmz Qyf QOy QblF Qbf2 QOz Qbw8 QbwA Qbf1 QCd Q6P Qbfl QbfT QbfS QbfG Qee Qb6 Qblo Qyq QblT QeH Qar QT Qag Qan QcZ QaJ QZ QbD Qbg QaF Qaj QaD QQ Qa6 Qab Qai QJ QaV Qac Qah QXS Qaa QN QG Qaz Qae Qbf Qau Qbvg QbXw QbXy Qes QbO Qbvb Qbvp Qbve QY Qzh QHs Qbvn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHS input ctxt s0 k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(YA,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YgwB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yiw pre parent) ->Y42 t parent cont/\Y1t s t parent/\YhGT t.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X Fit.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhHP input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Ygk4 input ctxt s0 k lower entry final child cr m out D U P TimeE(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yy _)Back:Yy t=Yy last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(hp0&Hp0&_&Hi&_).
assert(FieldsSame:forall i,i<=232 ->Yj t ev i=Yj a ev i).
{ intros i Small;destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
unfold Yj;rewrite AboveChild,High;[reflexivity| |];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split.
2:{ split.
- intro Same;unfold YF in Same,Active;rewrite(f_equal snd Exit:globals t=globals final),Active in Same;injection Same as<-;lia.
- intros _ base frames older Chain.
apply(Qbvn.YhGs a t ev rec older base frames Chain ActiveA(RoomA Fit)).
intros i I;apply FieldsSame;cbn[List.In]in I;intuition lia. }
assert(Mid:Y1t s a ev).
{ intros q Own FloorQ.
destruct(Y6j s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))). }
destruct(YhGv s a ev rec tail l Fr Sep X(fun q Cls Hand Away Cell=>proj2(proj1 Commit q Cls Away Hand Cell))Mid)as((v0&Place&Slot) &_).
exists v0;split;[|rewrite FieldsSame by lia;exact Slot].
intros b c B C0;rewrite FieldsSame in B,C0 by lia;exact(Place b c B C0). }
split.
2:{ exact(YhGV entry final t child cr sp rec Gap Cap SavedMark(proj1(proj2 Record))Continuation Watch Exit). }
intros q Own FloorQ.
destruct(Y6j s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_&Low&_).
rewrite AboveChild by lia;rewrite High by lia.
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))).
Qed.
End QbwB.
Module QbwC.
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
Import QkL Qjp QCV QbNr QbY6 QfM Q6P QbRc QNO QbXy Qyq Qar Qes Qr8 QbQG Qn9 QZ Qap QaF QaD Qgv QbO Qbk Qs5 QeN QaR QN QbXw Qd2 Q0E Qbkw Qb0 Qbvb Qbvp Qbve QY.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import Qae Qbvg QbY7 QbVu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Definition YhHT(s0 t0:S) (parent cr:word 64) :=Y42 t0 parent cr/\Y1t s0 t0 parent/\(~YF t0 parent ->~YHF t0/\YhGT t0).
Lemma YhHU:
~YhHT s t ev rec ->YgvV s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhGv s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell)))))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
End QbwC.
Module QbwD.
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
Import QkL QCV QbNr QbY6 QfM QbRc QbQG Qn9 Qap QaF Qgv Qbk Qs5 QaR QbXw Qd2 Q0E Qbkw Qb0 Qjp QbjI QZc Qbl1 Qbkt Qbk4 Qbl5 QhH Q6P QB9 Q1z QNO QbXy QbNG Qyq Qar Qes Qr8 QaJ QZ QaD QQ Qa6 QbO QJ Qac QeN QN QG QbwC Qbvp Qbve QY.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import Qae Qbvg QbY7 QbVu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yo s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhHV(z:S):
(forall q,Yex ev rec q ->(forall i,List.In i YjD ->q<>(ev+n2w i)%w) ->YeF ev rec q ->cellP s ev rec q(memory s q) ->YkD s z bs tx msg fence first ev rec q) ->YrS z t ev ->YhHT s t ev rec.
Proof.
intros Watch Tail.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhGv s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell)))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhHW post last ca o:Ygvo s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YrS after t ev) ->YhHT s t ev rec.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhHV post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaN _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
End QbwD.
Module QbwE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbjI QbbS QHs Q0m Q6P Qbfb QbfL Q8Y QbY7 Qyq QTl QbEZ Qkd Qes QaJ FrameIterationWork QbD QaF QaD QYH QaN QQ QbO Qab QJ Qac QeN QN.
Import QbwC Qbvo QbY4 Qae Qbvp Qbve QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhHX(s d h t:S)second r hp root stack parent cont tail l:Ygje bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YU s YA d ->Yl d=Yl s ->reached YA d(creation_body second)h ->Yl h=Yl s ->mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yo s hp ->w2n hp<=scratchStart ->~YhHT s t parent cont ->YgkT bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl pre ->Ygjd bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhGt s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YYE pre parent))as(K&A).
apply Lost;change(YhHT s(Yl t)parent cont);rewrite Back.
split;[exact(YhGw s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok(YYE pre parent))|].
split;[exact K|intro N;exact(False_rect _(N A))]. }
destruct(YPv h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target Yjk[] (creation_body second)=Some(YCd second))by(destruct second;[exact create2_cut|exact YfZr]).
destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(Yz0 _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_&
(tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End QbwE.
Module QbwF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0m Qhe QQG QbeZ Qbl3 Qbl4 Qbkw QbeY Q6P Qbfk Qbfb Qbfl Q8Y Qb6 Qyq Qar Qgw QU Qes QaJ QaD QQ QbO Qab QJ Qac QeN QN Qaq QdC Qbl6 QZc Qa6 QG Qb0 QaF Qaa Qbl9 Qaz Qaj Qav QT QblK Qbk4 QbjI QblF Qai Qan.
Import QbwB QbwD QbwC QbwE Qbks Qbl2 QbfL QbZ FrameIterationWork Qbn QbY4 QaV Qae.
Import Qbvb Qbvp Qbve QY Qzh QHs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhHY(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let d:=Ybk(Ya0 s)pc in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeA bs tx msg fence first s ->Ygje bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YU s YA d ->reached YA d(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yiw pre parent) ->YhHT s t parent cont.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Flow Fit.
pose proof(Yn _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
apply NNPP;intro Lost.
pose proof(YhHU s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhHX bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(Ygvs s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Ynu bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(YgwC s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
- exfalso.
destruct Hit as(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&EqPre&Origin&Entry&At&Outcome&Setup&Body&InnerFlow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&OldWatch&Warm&prior&ca&Cut&PriorLive&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive&Nonce&Reject).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YF in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
apply Lost.
exact(YhHW s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- apply Lost.
destruct Flow as[(v&Ret)|(ex&Err)].
+destruct(YhHS input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ v Ret)root stack parent cont tail l Nest X Fit)as(Place&Frozen&Mark).
split;[exact Place|].
split;[exact Frozen|intros _;split;[|exact Mark];intro Shape].
destruct(YgvM s bs pl rows n bo arr tx log buf address msg fence first lo t input ctxt s0 k d kb h t second r lower
D Site Via U P Time Floor eq_refl Layout Order Before After Mh Miss Shape(or_introl(ex_intro _ v(conj Ret eq_refl))))as(en&ca&z&last&o&m&G).
repeat match type of G with _/\ _=>destruct G as(_&G)end.
destruct G as(ex&Err&_);congruence.
+destruct(YgwL input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))as(ev&rec&Stack&_&_&_&Watch&Step).
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YF in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
exact(YhHV s t ev bs tx msg fence first root stack rec tail l heap
Nest X Heap Hi t Watch(YYE t ev)).
Qed.
End Loss.
End QbwF.
Module QbwG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QCV QbcC QblG QbcD QIy Qbvt QbbF QSP QbXu QyR QbEX Qd2 Qap QbK Qyw QQ QeF Qab Qao QJ Qbu Qzh Qaa QN Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiw x ev).
Definition YhHZ:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma YhHa early second:exists k sh args suffix,creation_cut early second=Seq YhHZ(DecCall k sh(strlit "stack_pop")args suffix) /\
Yj9(pair_store second 2)(effect_function(Ygbh second)5)suffix=true.
Proof. destruct early,second;do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. Qed.
Lemma YhHb(h y:state 64 F)early second:mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcF(creation_cut early second)h Inv site f args) ->Y3Q(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yj9(pair_store second n)(effect_function(Ygbh second)5)q=true ->Yd0(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YhH2 o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move h(creation_cut early second) (Ygbh second)
(fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold Ygbh in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold YfZt in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold Ygbh in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R];
[unfold YfZt in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhHa early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhHZ,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ydq _(YbV 8)YhHZ ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(entry_transfer o bs tx msg fence first ev rec a P Move)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj2(proj1(proj1(proj1 Ie)))))as St.
refine(YgwF e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(Yn _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es Me(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(YvA stmt e ev rec Me Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgYx stmt e ev rec(rec+n2w i)%w _ Me Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
End Prefix.
End QbwG.
Module QbwH.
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
Import QCV QbkM Qbca QSa Qxl QbW5 Q1z QRi QbcH QbcD QIy QTS Qyq Qar Qsq Qan Qap QbK QaD QQ QN Qau Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhHc x z hp top:fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws&item&labels&Work&PW&Placed&Loc&Cache&Gap0&Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb
Out Floor(proj1 Work)Before After Rows Cache)as(NewRows&NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&q&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
pose proof(Yc3 x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.
Theorem YhHd h early second:mapped h ->Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3Q(creation_cut early second)h(fun x=>
((YkD s x bs tx msg fence first ev rec watch/\
Has x/\Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\
Yj4 bs pl rows n bo arr tx log buf msg fence first x/\Ylw s x ev msg) /\
Yad x ev/\Y8 x) /\record_words s x rec).
Proof.
intros M Steps;apply(Ygbw _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Ygbl early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc3 x hp q H Q)as ->;exact Bound. }
destruct(Ygch s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
exact(conj(conj(conj Wz(conj(YhHc _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End QbwH.
Module QbwI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QHs QbwH Qbca QSa QHV QbW5 Q1z QbbY QRi QbcH QbcD QbfJ QbfI Qee QIy Qbbu Qbky Qbvu QbXz QTS Qyq Qar QY QT QU Qkh Qsq Qan QZ Qap QbK Qaj QaD QgB QYH QQ Qa6 QSw Qab Qai Qao QJ Qac Qzh Qaa QN QG Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Offset.
Context(off:N)(Small:off<=232).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhHe input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yj z ev off=Yj x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgjS h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(Ygb3 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgvZ off Small input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Offset.
Section Prefix.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem YhHf h early second:mapped h ->Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3Q(creation_cut early second)h(fun x=>
(((YkD s x bs tx msg fence first ev rec watch/\
Has x/\Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\
Yj4 bs pl rows n bo arr tx log buf msg fence first x/\Ylw s x ev msg) /\
Yad x ev/\Y8 x) /\record_words s x rec) /\Yiw x ev).
Proof.
intros M Steps;apply(Ygbw _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit((((W&Lx&Rest) &Bg) &Rx) &Fit)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Ygbl early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc3 x hp q H Q)as ->;exact Bound. }
destruct(Ygch s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
split;[|exact(YhH5 x z ev Fr Fit(fresh_high _ _ _ _ Out))].
exact(conj(conj(conj Wz(conj(YhHc bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End QbwI.
Module QbwJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbmq Qbcg QHs QbwG QbwI Qbdj QblG Qbca QfM Qxl QbW5 Q1z QRi QbcD QbfJ Qee QIy Q37 QbmH QNO Qbvu QbXz QbY0 QTS QSP Qbvv Qyq QbVo QEP Qar QY QT Qag Qkh Qav Qd2 Qb0 Qan QaJ Qap QbK Qaj QaD Qgv QbEM Qcd QYH QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qzh Qaa Qkc QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhHg input ctxt s0 k sys d lower h pre early second ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->Yiw pre ev.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygcm s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor YgdB YgdD).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yal _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yal _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhHf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YYB start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
refine(proj2(YhHb s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h pre early second Mh _ Pair _ Run)).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yjj start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yiw z ev ->
(((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec) /\Yiw z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfs s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgjT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)| |].
2:{ apply(YZv x z ev Fit);intros off Bound.
exact(proj2(proj2(YhHe off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body))). }
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhH6 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhH8 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QbwJ.
Module QbwK.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Q8Y Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc Qb0 QbK Qe7 Qbk QbuD Qbvg QbVu QbvC QbvB Qbaj QbV QbO QwS Qae QeN Qes Qfa QjN Qbvy Qbw6 Qbw7 QbwF Qi1 Qa8 QbwJ QHs QbbE QbcD QNO QCV QLP Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHh lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->YkE x ->YrF x ->YUc(dec_clock x)y ->YhGd x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch.
refine(YhHO start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
destruct Pc as(pc& ->).
assert(Cre:exists second,YaA(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Kind as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(Yjj _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygjf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YF in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(YlC x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(Yhq x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
refine(YhHY bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow _).
intros pre Exec.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Ykg(dec_clock x)ev rec 112 Fr Gap(proj1 Xt)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(change(YF x child)in E';unfold YF in E';rewrite E in E';now injection E').
subst child.
exact(YhHg(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys _ lower h pre false second ev rec kb(ev+n2w 112)%w
D Sys(Yn _ _ _ _ _ _ Iter Site)Hit U P Time ltac:(lia)Order H Exec Before After
Buffer Arena Fr Gap(proj1 Xt)Cls Hand Cell TickLayout(ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj(proj2(proj1(proj2 Gx))) (proj1(proj2 TickRead)))) (proj1 TickRead ev E)).
Qed.
End Cleanup.
End QbwK.
Module QbwL.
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
Import QN Qap Qb5 QoT QbK Qce.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaI Qb8V QhF QY QB4 QmA Qby Qb9 Qae QaA Qas QajJ Qlw Qbqv Qqz Qb5 QZ Qb0 QaF QdE.
Lemma head_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YtP bs pl rows n bo arr tx log builder msg fence first s ->YJ9 s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L)).
destruct(YUi s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma YhHi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:YtP bs pl rows n bo arr tx log builder msg fence first s ->YF s ev ->exists a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(_&child&rec&a&b&_&_&_& (E&_) &L)Act.
unfold YF in*;rewrite Act in E;injection E as<-;now exists a,b.
Qed.
Lemma YhHj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec:YtP bs pl rows n bo arr tx log builder msg fence first s ->YF s ev ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yaz t ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory t q=memory s q) ->Yby t msg ->YqX s t bs tx msg ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros R E Tables St Fr Low Gap High Order Re.
destruct(Re(head_reads s bs pl rows n bo arr tx log builder msg fence first R))as(Reads&Keep).
refine(Yh71 t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap(proj1 St)_).
destruct(YhHi s bs pl rows n bo arr tx log builder msg fence first ev R E)as(a&b&_&_&A&B).
assert(H:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;apply High;destruct Fr as(L&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybg;unfold Yaa in*;unfold Yj in H,Keep;split;rewrite H,Keep by auto;assumption.
Qed.
End QbwL.
Module QbwM.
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
Import QbwL Qlw Qar QY Qap QaF Qro QdE Qk9 Qmj Qfq Qce Qac QN Qdv Qbo.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(YtP(F:=F)bs pl rows n bo arr tx log builder msg fence first).
 
Definition YhHk(s:S)ev:Prop:=Yet s bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma YhHl(s:S)ev:RH s ->YF s ev ->YhHk s ev.
Proof.
intros R A;exact(conj(proj1 R)(YhHi s bs pl rows n bo arr tx log builder msg fence first ev R A)).
Qed.
Lemma YhHm(s:S)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->YhHk s ev ->RH s.
Proof.
intros Fr L Gap St(Ix&a&b&Link).
split;[exact Ix|exists ev,rec,a,b;exact(conj Fr(conj L(conj Gap(conj St Link))))].
Qed.
Lemma YhHn(s t:S)ev:YhHk s ev ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->YhHk t ev.
Proof.
intros(Ix&a&b&L)K D B W H.
split;[exact(YSu s t _ _ _ _ _ _ _ _ _ _ _ _ Ix K D B W)|].
exists a,b;exact(YyR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K D B W H).
Qed.
Lemma YhHo(s t:S)ev:Yl t=Yl s ->YhHk s ev ->YhHk t ev.
Proof.
intros E R;refine(YhHn s t ev R _(f_equal memaddrs E)(f_equal be E)_ _).
- intros;now rewrite(f_equal globals E:globals t=globals s).
- intros;now rewrite(f_equal memory E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal memory E:memory t=memory s).
Qed.
Lemma YhHp(s t:S)ev hp top:YhHk s ev ->table_heap_frame s t hp top ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->YhHk t ev.
Proof.
intros(Ix&a&b&Tables& (floor&Rows) &Links) [H P Al Span BG TG D B W]Slots.
pose proof(Yfaz s t bs pl rows n bo arr tx log builder msg fence first hp top Ix H P Al Span BG TG D B(fun q _=>W q))as New.
destruct(Yfb0 s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp Tables H Rows Links D B(fun q _=>W q)Slots)as(R&L).
split;[exact New|exists a,b;exact(conj(proj1(proj1 New))(conj(ex_intro _ hp R)L))].
Qed.
End ReturnReads.
End QbwM.
Module QbwN.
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
Import Qlw QbwM QbP QY Qhr Qag Qe5 Qf5 QZ QbD QaF QQ Qcr QoF QN Qgx Qay Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhHq(s t:S)p bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ycl t ->evaluate(YwS,s)=(None,t) ->YF s p ->YhHk bs pl rows n bo arr tx log builder msg fence first s p ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Ms Stack Run P RR.
pose proof Stack as St.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct St as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YtI en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
change(YF s ev)in A;unfold YF in A,P;rewrite P in A;injection A as<-.
destruct Stack as(v&b0&_&_&_&Av&Cr&More).
unfold YF in Av;rewrite Ev in Av;injection Av as<-.
rewrite Cur in Cr;injection Cr as<-.
destruct(YnS en u p rec err rv[]eq_refl Ms E P C Fr Gap eq_refl Body)as(_&High).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(YhHm _ _ _ _ _ _ _ _ _ _ _ _ _ p rec Fr Lo Gap(conj Ev(conj Cur More))_).
refine(YhHn _ _ _ _ _ _ _ _ _ _ _ _ s(set_locals(locals s)u)p RR _ D Byte(fun a B=>Words a ltac:(lia))_).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];cbn;tauto.
- intros j J;unfold Yj;apply High;split.
+intros i I Eq;apply Yds in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbwN.
Module QbwO.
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
Import QbrY QbXN Qp6 Qwc Qlw Qqz QbwN QbwM QU6 Qdb Qar Qhr Qfa Qcv QhU QmY QcW FrameIterationWork Qba QaF QaD Qa1 QQ QbO Qcr QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhHr(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->YbS start y ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhHk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z p) ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(St:Ycl y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcE y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Rz.
destruct Suffix as[EndZ|(h&u&H&Catch&U)].
- destruct St as(v&b&Fr&Lo&Gap&Stack).
pose proof(proj1 Stack)as Act;unfold YF in Act.
rewrite(f_equal globals EndZ:globals y=globals z),(proj1 Exit)in Act;injection Act as<-.
exact(YhHm _ _ _ _ _ _ _ _ _ _ _ _ y p b Fr Lo Gap Stack(YhHo _ _ _ _ _ _ _ _ _ _ _ _ z y p EndZ Rz)).
- assert(Su:Ycl u)by(change(Ycl(Yl u));now rewrite<-U).
refine(Y3X _ _ _ _ _ _ _ _ _ _ _ _ u y U _).
refine(YhHq h u p _ _ _ _ _ _ _ _ _ _ _ _ _ Su Catch _(YhHo _ _ _ _ _ _ _ _ _ _ _ _ z h p H Rz)).
+change(mapped(Yl h));rewrite H;exact(YQ _ _ _ _ Call Me).
+unfold YF;rewrite(f_equal globals H:globals h=globals z);exact(proj1 Exit). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QbwO.
Module QbwP.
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
Import Qlw QbwM Qar QY Qac QN Qdv Qbo.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(YtP(F:=F)bs pl rows n bo arr tx log builder msg fence first).
Definition YhHs(i:N):=(i=168 \/i=176) \/ (i=24 \/i=40).
Definition Y8X(base s:S)ev:Prop:=YhHk bs pl rows n bo arr tx log builder msg fence first s ev/\
forall i,i=24 \/i=40 ->Yj s ev i=Yj base ev i.
Lemma YhHt base(s t:S)ev:Yl t=Yl s ->Y8X base s ev ->Y8X base t ev.
Proof.
intros E(R&Buf);split;[exact(YhHo _ _ _ _ _ _ _ _ _ _ _ _ s t ev E R)|].
intros i I;exact(eq_trans(f_equal(fun x:S=>Yj x ev i)E)(Buf i I)).
Qed.
Lemma YhHu base(s t:S)ev:Y8X base s ev ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory s q) ->
(forall i,YhHs i ->Yj t ev i=Yj s ev i) ->Y8X base t ev.
Proof.
intros(R&Buf)K D B W H;split.
- exact(YhHn _ _ _ _ _ _ _ _ _ _ _ _ s t ev R K D B W(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
Lemma YhHv base(s t:S)ev hp top:Y8X base s ev ->table_heap_frame s t hp top ->
(forall i,YhHs i ->Yj t ev i=Yj s ev i) ->Y8X base t ev.
Proof.
intros(R&Buf)Fm H;split.
- exact(YhHp _ _ _ _ _ _ _ _ _ _ _ _ s t ev hp top R Fm(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
End ReturnReads.
End QbwP.
Module QbwQ.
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
Import Qei Qgk QY QT QyS QTn QBr Qv3 Qap QakK QkM Qqe QaF QnW QaU QaZ QQ QTD QXc QxF Qad6 QdZ Qrq QRG QvL Qce QJ QbDZ Qkz QN QQ4 Qad QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhHw(ev a:word 64):=exists j,YhHs j/\ a=(ev+n2w j)%w.
Lemma YhHx ev a:YH ev ->YhHw ev a ->w2n ev<=w2n a/\(forall i,i<=232 ->~YhHs i ->a<>(ev+n2w i)%w).
Proof.
intros Fr(j&J& ->);unfold YhHs in*;split.
- rewrite frame_offset by(first[exact Fr|lia]);lia.
- intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite !frame_offset in Eq by(first[exact Fr|lia]);lia.
Qed.
Lemma YhHy {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->forall a,YhHw ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YhHx ev a Fr Watch)as(Above&Off).
assert(Free:YdDC ev a)by(intros i I;apply Off;unfold YhHs;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDH s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUa s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhHz {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,YhHw ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhHy en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhHy en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YhI0 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->forall a,YhHw ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YhHx ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;unfold YhHs;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yz<=w2n ev)in Low;lia|exact Sep].
Qed.
End QbwQ.
Module QbwR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwQ QbwM Qar QY QyS Qa2 QTn Q7a QBr Qv3 Qap QakK QnW Qbn QQ QTD QxF Qhy Qrq QRG QbDZ QN QEL QQ4 Qad QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Import QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Section ReturnResultReads.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(Y8X(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhI1(s t:state 64 F)ev rec:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->RR s ev ->RR t ev.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YhHv _ _ _ _ _ _ _ _ _ _ _ _ base0 s t ev hp top Ls _ _).
2:{ intros i I;apply(YhI0 s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero Run);exists i;auto. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yqj;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yz)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YhI2(s t:state 64 F)p ev rec r:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->RR s ev ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->RR t ev.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YhI1 s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(YhHu _ _ _ _ _ _ _ _ _ _ _ _ base0 u t ev GU _ D B Low _).
- intros k I;refine(YbI k _(Ybx k 8)(Yzh p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros i I;destruct Q as[->| ->];eapply(YhHz u t _ ev rec r Mu Fr(proj1 Iu)Push Flow);exists i;auto.
Qed.
End ReturnResultReads.
End QbwR.
Module QbwS.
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
Import QblR Q6P Qwc QbQv Qqz Qblf QbwM QbwR Q96 QEM QbP Qar QY Qa2 QbA3 QbA0 QU QzS QAT Q87 Qb9i QBr Qv3 QcZ QZ QfQ QbV QaF QbK QnW QaD QRV QQ QJE QNY QxF Qrq Q2k QPR Qb9v Qs5 Qb9u QiJ QaE QVl Qac QoF Qby Q3X QeN QN Qdv Qat Qd3 QUG Qbf Qad QoT Qb5 Qap Q8Z QmG Qkk QbwP Q8W.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhI3(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Y8X bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(YgxH s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
refine(YhI2 _ _ _ _ _ _ _ _ _ _ _ _ s c v Yz4 parent previous o(or_introl eq_refl)Mc Fr Ic FC _ Tail Flow).
pose proof(YQ _ _ _ _ Roll Mu)as Ma.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
pose proof(YhHl _ _ _ _ _ _ _ _ _ _ _ _ a parent(conj(proj1 Ja)(proj1(proj2 Ja))) (proj1(proj1 Ia)))as Ra.
pose proof(YLS a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ra0:Y8X bs pl rows n bo arr tx log builder msg fence first s a parent).
{ split;[exact Ra|intros j J;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
refine(YhHu _ _ _ _ _ _ _ _ _ _ _ _ s a c parent Ra0 _ D B _ _).
+intros key I;refine(YbI key _(Ybx key 8)YnM _ a c _(proj1 Ma)Account).
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros q H;apply Keep;intros i I Eq;subst q;cbn in I;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J;unfold YhHs in J;apply Keep;intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhI4(s u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybg s parent msg ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,c) ->Yee c parent previous bs pl rows n bo arr tx log builder msg fence first ->Y8X bs pl rows n bo arr tx log builder msg fence first s c parent.
Proof.
intros builder Joint Fr Parent Mu Above Ch Iu View Cu Pu Logs Fu Succ Ic.
destruct(Yf8L s u parent previous bs pl rows n bo arr tx log builder msg fence first Joint Fr Parent Iu View)as(a&b&LinkU).
assert(Site:Qb9u.Yf8x u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yg0r u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
split.
2:{ destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf8y u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
intros i I;rewrite Fields by(unfold YAi;cbn;intuition congruence).
injection View as Mem Dom Be;unfold Yj;now rewrite Mem. }
split;[exact(proj2 Ic)|exists a,b].
assert(Extra:YuS u(Yf8z parent)).
{ destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_).
pose proof Pu as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
pose proof(YfA9 u parent previous(YeM u parent previous Pu))as Own0.
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
assert(D0:QbA3.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(YfA1 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 Iu))Ptr Limit).
destruct(YfA2 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfSW u parent child Mu(proj1(proj1 Iu))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo addr A.
exact(YfId u bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]parent previous hp old fresh warm Cu(or_introl eq_refl)L tab Htab keys nodes ord cap size stride R ns Ns Lo addr A). }
intros en dst src At D S;right;right;right.
destruct(Yf9s u en parent dst(proj1 Mu)(proj1(proj1 Iu))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf9n u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(top2&Ptr' &Lo&Hi).
assert(Re:YmV en tab kk nn oo cc sz st).
{ refine(YUN u en tab kk nn oo cc sz st Ready(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists top2;split;[exact Ptr'|lia].
- intros addr A;rewrite Mem2;exact(Keep addr A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros addr A;pose proof(Yf90 parent addr Fr A).
split;[change(w2n Yz)with scratchStart;lia|unfold YFl,Yth;lia]. }
exact(Yf93 u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ a b Mu Fr Above Ch Iu LinkU Site Extra Succ).
Qed.
Theorem YhI5(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaM x child rec((parent,previous)::rest) ->Yka x s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Y8X bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(YgxG start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhI3 s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(YgxI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhI2 _ _ _ _ _ _ _ _ _ _ _ _ s c v Yue parent previous o(or_intror eq_refl)Mc Fr Ic FC _ Tail Flow).
exact(YhI4 s u c child parent previous Joint Fr Parent Mu Above Ch Iu View Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Ic).
Qed.
End Return.
End QbwS.
Module QbwT.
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
Import QY QpU QU QUT Qpz QJv Qrq QJ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YhI6 root(start s t:S)child empty o:reached root start Yd5 s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Yi7,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->let x:=set_var(strlit "empty")(ValWord empty)s in
exists p v,Ya x(strlit "child")child/\
((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs)) /\
reached root start p x/\evaluate(p,x)=(o,v) /\Yl t=Yl v.
Proof.
intros At Kind Child Empty Body GoodFlow x.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as D.
assert(G:eval s YTn=Some(ValWord(n2w 1)))by(unfold YTn;cbn[eval];rewrite Kind;reflexivity).
assert(Enter:reached root start YbNn s)by(exact(reached_child _ _ _ _ _ _ D(branch_run _ _ _ s _ G))).
let other:=eval cbv delta[Yi7 Yd5]iota beta zeta in(match Yi7 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YTn YbNn other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNn,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))YbNo s(ValWord empty)Empty eq_refl))as ChoiceAt.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNo,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(Yk4 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(Yk4 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(Yk4 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Yme _ _ _ _(QU.Ybe x _ _(n2w 160)Cx)E)as Cell.
rewrite(proj2 create_choice_shape)in ChoiceAt.
destruct(classic(err=n2w 0))as[->|NZ].
- assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice.
exists Yzs,v;refine(conj Cx(conj(or_intror(conj Cell eq_refl))(conj _(conj Choice eq_refl)))).
exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
- assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
exists YjF,v;refine(conj Cx(conj(or_introl(conj _ eq_refl))(conj _(conj Choice eq_refl)))).
+intro Z;assert(Z0:Yj s child 160=panSem.Word err)by exact Cell;congruence.
+exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
Qed.
End QbwT.
Module QbwU.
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
Import QbwT QbwM Qar QY QyS Qag Qa2 QU QUT Qcc Qcv Qpz Qv3 QZ Qap QbU Qbt QaF QJv QQ Qrq QJ Qac QN Qdv QcJ QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(Y8X(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example release_keys:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)Yl2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_dispatch_reads(en s last:S)result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcv.finish_body en Yd5 s ->YH parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs)) ->reached Qcv.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhI6 Qcv.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as O.
pose proof(YhHt _ _ _ _ _ _ _ _ _ _ _ _ base0 v t parent Frame O)as R.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact R].
pose proof Fr as(Pf&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Keep:forall q,w2n q<>w2n parent ->memory last q=memory t q).
{ intros q Off.
refine(Yg3 Yi6 t q(proj1 Mt)_(Yi6,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax8 as(Calls&Glob&Checked).
apply(YBO _ _ _ _ _ _(proj1 Mt)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Checked).
intros i[<-|[]]Eq.
rewrite Eq,(proj1 WORD_ADD_0)in Off;lia. }
destruct(evaluate_invariants _ _ _ _ Release)as(D&_&B&_).
refine(YhHu _ _ _ _ _ _ _ _ _ _ _ _ base0 t last parent R _ D B _ _).
- intros k I;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_keys _ I)t last _(proj1 Mt)Release).
- intros;apply Keep;lia.
- intros i I;unfold YhHs in I;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End QbwU.
Module QbwV.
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
Import Qbg4 Qbro Qbfy QbQE Q7h Qqz QbwS QbwU QbwM Q8Z QbiE QU6 Qar QY QZ QaF QbK QnW QoT QQ QJE QNY Qce Qac QaR QN Qd3 QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhI7(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:mapped s ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh8v head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YgmD s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YLh child a Fc(or_intror L)))).
assert(St:Ya5 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YgmF s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeQ bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y8s s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y8s s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
refine(YhHt _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiV mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
enough(Lost:Y8X bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
exact(YhI3 bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok).
Qed.
End QbwV.
Module QbwW.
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
Import Qwc QbQv QbiI Q96 QbP Qar QY QU QcZ QfQ QaF QbK QnW QQ QJE QNY QxF Qrq QVl Qac QoF Qby QeN QN QQ3 Qdv Qd3.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YhI8 {F}(head s u v:state 64 F)child rec parent previous kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Y9q bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(Yfn s parent previous) ->Ya u(strlit "child")child ->Ya u(strlit "out_start")(Yaa(memory s)rec 72) ->Ya u(strlit "out_size")(Yaa(memory s)rec 80) ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(None,v) ->Yw0 v scratchStart(w2n previous).
Proof.
intros builder G M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Off Size Which Arm.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
exact(YgrD head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf).
Qed.
End QbwW.
Module QbwX.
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
Import QbwM Qar QY Qa2 Qv3 QZ Qap QbU Qbt QaF QQ QJ QN QQ3 Qdv QbX QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section ReturnCopy.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(Y8X(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)Yl2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)Yl2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhI9(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yw0 x scratchStart(w2n rec) ->evaluate(Yso,x)=(None,s) ->evaluate(Yi6,s)=(r,t) ->RR x ev ->RR t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YQ _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Ydfz x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhHu _ _ _ _ _ _ _ _ _ _ _ _ base0 x t ev Gi _(eq_trans Dom Dx) (eq_trans Be Bx)_ _).
- intros k I;rewrite Keys by exact I.
exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros i I;unfold YhHs in I;unfold Yj;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
End ReturnCopy.
End QbwX.
Module QbwY.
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
Import QbwX QbwM Qar QyS Qag QU Qcc Qcv Qpz Qv3 QmG Qap QaF QJv QQ QxF Qrq QJ QN Qy7 QQ3 QcJ QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(Y8X(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhIA(en s last:S)result parent prev kind:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcv.finish_body en Yd5 s ->YH parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->
(forall p v,(p=YjF \/p=Yld) ->evaluate(p,s)=(None,v) ->Yw0 v scratchStart(w2n prev)) ->
(forall p v o,(p=YjF \/p=Yld) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjF \/p=Yld) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjF;now split;[left|].
- exists Yld;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YhI9 _ _ _ _ _ _ _ _ _ _ _ _ base0 u t last parent prev _(YQ _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(Account p u None Which Arm(or_introl eq_refl))).
Qed.
End Reads.
End QbwY.
Module QbwZ.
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
Import QblR QbwW Qwc QbQv Qqz QbwS QbwY QbwM QU6 Qar Qcv QaD QQ QbQz QN QbwP.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhIB(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YAA bs pl rows n bo arr tx log buf address msg fence first lo start x ->YrH x en child rec parent prev kind message rest ->Yka x en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped en ->G en ->Y9q bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z parent.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(YhHt _ _ _ _ _ _ _ _ _ _ _ _ en last z parent(eq_sym End)_).
refine(YhIA _ _ _ _ _ _ _ _ _ _ _ _ en en u last result parent prev kind Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhI8 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhI5 bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
Qed.
End Return.
End QbwZ.
Module Qbwa.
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
Import QbbU QbwQ QbwM Qar QY QZ Qap QaF QnW Qbn QQ Qce QN QEL QbbT QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIC(base0 s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Y8X bs pl rows n bo arr tx log builder msg fence first base0 s ev ->Y8X bs pl rows n bo arr tx log builder msg fence first base0 t ev.
Proof.
intros builder M Fr Ix Run Flow R.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
refine(YhHt _ _ _ _ _ _ _ _ _ _ _ _ base0 z t ev End _).
refine(YhHu _ _ _ _ _ _ _ _ _ _ _ _ base0 s z ev R _(eq_trans D Dx) (eq_trans B Bx)W _).
- intros k I;rewrite<-G;apply Keys;apply List.in_or_app;right;apply List.in_or_app;now left.
- intros i I;unfold Yj;rewrite(YhHz x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow _(ex_intro _ i(conj I eq_refl))).
unfold YhHs in I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia.
Qed.
End Qbwa.
Module Qbwb.
Import Qcz QdD.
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
Import Qqn QbiO Qbg4 QbwL Qp6 Qbry Qwc Qbfy QbQE Qee Q7h QHf QbwS Qbwa QbwU QbwM Qbfx Q8Z QbiE QU6 QbNo Q96 QbP Qar Qb5 QY QT QyS QBr Qcv QmG Qan QZ QaF QnW QaD QQ QJE QNY Qa6 Qai QJ Qac QaS QoF Qby QaR QN Qdv QG QbbT QdX QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhID input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh9A input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
refine(YhHt _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Pm:Ybg mid parent msg).
{ pose proof(proj2(Replay(head_reads s bs pl rows n bo arr tx log builder msg fence first(conj(proj1 Joint)(proj1(proj2 Joint))))))as Keep.
unfold Ybg,Yaa in Parent|- *;unfold Yj in Keep,Slot;rewrite !Slot,!Keep by(auto;lia);exact Parent. }
pose proof(Y6Y x child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Cx(or_introl eq_refl)Px Mx Fr Above Name Ix Own Fl)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mx)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head x c child parent prev bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Above Name Ix Pl Bo Gx Sites Succ)as(_&Ic&Fields).
enough(Lost:Y8X bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
refine(YhIC mid c y parent prev o bs pl rows n bo arr tx log buf msg fence first(YQ _ _ _ _ Succ Mx)Fr Ic Tail Ok _).
refine(YhI4 bs pl rows n bo arr tx log buf msg fence first mid x c child parent prev Jm Fr Pm Mx Above Name Ix _ Cx Px Own Fl Succ Ic).
now rewrite MemX,Dom,Byte.
Qed.
End Qbwb.
Module Qbwc.
Import Qcz QdD.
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
Import QIx QblR Qbg4 Qbrc Qp6 Qbro Qwc Qbfy Qee Qb6 Qqz QbwV QbwZ Qbwb QbwM Q8Z QU6 Qdb Qar QY QT Qcv Qan QZ QaF QaD QQ Qa6 Qai QJ QN QG QdX Qad QbwP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhIE input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygj8 bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhID input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhIF input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->
(kind=n2w 2 ->YcB bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhIB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhIE input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh8U start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhI7 before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh8w head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbwc.
Module Qbwd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkF QxY Qdb Qgq Qh5 QbV QaF Qbk Qby QN Qa8 Qi1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
 
Lemma YhIG(start s y:S)child rec parent prev rest:YbS start s ->YTj start y ->YaM s child rec((parent,prev)::rest) ->YF y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->Yd1 s y parent prev ->
(exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(Yaa(memory s)rec 56)<=w2n fp) ->
(forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YbS start y.
Proof.
intros(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&_&PBuf)
(p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1)
(E&R&Chain)A Cur Obs(fp&Fp&Upper)Keep.
unfold YF in Ec,E,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YF in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind msg xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
destruct(YpS _ _ _ _ _ NP)as(Links&_).
pose proof(YpA s y parent prev _ _ SpP Links Obs)as Sy.
pose proof(YlC _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists parent,prev,rest,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1 _))))).
destruct(Yg12 _ _ _ _ _ _ _ PBuf)as(Lo&Len&Fit&_&Tail).
split.
- exists fp;split;[exact Fp|].
assert(H:forall i,i=24 \/i=32 \/i=40 ->Yaa(memory y)parent i=Yaa(memory s)parent i).
{ intros i I;unfold Yaa;now rewrite Keep. }
rewrite !H by tauto;lia.
- exists fp;split;[exact Fp|].
eapply Yg10;[|exact Upper].
eapply Yg11;[|exact Tail].
intros a I;apply Obs;exact(Yg17 _ _ _ _ _ _ NP I).
Qed.
End Qbwd.
Module Qbwe.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QadL Qcc Qag.
Lemma YhIH {F} root(start:state 64 F)key sh e q(s t:state 64 F)tag exn:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception tag exn),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(Exception tag exn),u) /\globals t=globals u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YhII {F} name key tail(s t:state 64 F)w tag exn:Ya s key w ->evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(Exception tag exn),t) ->evaluate(tail,set_global name(ValWord w)s)=(Some(Exception tag exn),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Example creation_prefix_keeps_cont:keeps_key(strlit "cur_cont")Ymw Ycs=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhIJ {F}(s t:state 64 F)kind:Ya s(strlit "kind")kind ->kind<>n2w 2 ->evaluate(Ycs,s)=(None,t) ->t=s.
Proof.
intros K NZ E;unfold Ycs in E;cbn[drop_declarations Yi guestFn_finish_child body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Off:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Off in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Theorem YhIK {F} (s t:state 64 F)child rec parent previous kind msg tag exn:code s=Yh ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous kind msg -> (kind=n2w 2 ->forall en:state 64 F,reached finish_body s Ycs en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->Ye0 Ycs en(rec+n2w 8)%w) ->evaluate(Yi guestFn_finish_child,s)=(Some(Exception tag exn),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) \/FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YhIH _ _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YhIH _ _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YhIH _ _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YhIH _ _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YhIH _ _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with Ycs in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(Ycs,entry))as[r mid]eqn:Pre in Body';destruct r as[v|].
{ injection Body' as ->End;left.
assert(G:globals t=globals mid)by congruence;rewrite G,(Yar _ _(proj2 active_writer_table)(Ycs,entry)Code creation_prefix_keeps_cont _ _ Pre);exact Rec. }
right.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(YlD(strlit "rec")Ycs eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(YlD(strlit "parent")Ycs eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ destruct(decide(kind=n2w 2))as[Create|Ord];[|rewrite(YhIJ entry mid kind K Ord Pre);exact Prev].
unfold Yj;rewrite(Yg3 Ycs entry(rec+n2w 8)%w Code(ParentSlot Create entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (Ycs,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YhII _ _ _ mid _ _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEC pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6E st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbwe.
Module Qbwf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QNS QPY Qpz Qv3 QU QpU QaF QZ Qap Qbl QY SiteTracker QbQJ QJ QQ QT QN Qao Qaa Qab Qby Qcx QcY Qrq QxF Qag ProtectedGlobal Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics.
Import QaK Qaj QcZ Qch QYX QkF Qbx QL5 Qcv Qkr QG Qba Qa1 QIe QaP QbK QWy QY FrameIterationWork.
Import QbRJ QSO QvL QmG Qae Q2W QRa Qei QdZ Qjr Qad Qac.
Import lemmas.
 
 
Import Qc8 Qav QkA Qmz Qc7 Qkp QkV Qax Qss Qsc Qco Qag Qdu Qaf.
 
Lemma YhIL {F}(sn mid:state 64 F)r:code sn=Yh ->evaluate(Ycs,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "frame_mem_ptr")=FLOOKUP(globals sn)(strlit "frame_mem_ptr").
Proof. intros C E;refine(Yar _ Yg83 _(Ycs,sn)C _ r mid E);vm_compute;reflexivity. Qed.
Lemma YhIM {F}(sn mid:state 64 F)cap:code sn=Yh ->Yd8 cap(globals sn) ->evaluate(Ycs,sn)=(None,mid) ->Yd8 cap(globals mid).
Proof.
intros C O E;refine(YY7 Ycs sn mid cap None C _ _ _ O E Logic.I);[vm_compute;reflexivity|vm_compute;reflexivity|].
intros k I;revert k I;apply(forallb_forall(fun k=>keeps_key k(fun _=>true)Ycs));vm_compute;reflexivity.
Qed.
 
Import QkW QSN QAv QhF.
 
 
Import QNw Qcs Qi3 Qj1 QfR QcU Qbj QdA.
 
Definition YhIN(p:prog 64):=match p with|Seq(Assign Global k(Var Local x))_=>bool_decide(k=strlit "ev") &&bool_decide(x=strlit "parent")
|_=>false end.
Example creation_rest_heap_checks:forallb(YaG YhIN Qi3.writer_family)(functions guestAst)=true/\
forallb(YaG YhIN Yjn)(functions guestAst)=true/\
excludes_site YhIN Yjn Yf3=true/\
YhIN QG.entry_call=false/\YhIN(Seq Yf3 YnL)=false/\
YhIN YLO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhIO input ctxt s0 k fin sn mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Qcv.finish_body fin ->lreach(Yi guestFn_finish_child)fin Ycs sn ->evaluate(Ycs,sn)=(None,mid) ->exists hp,Yo mid hp/\w2n hp<=scratchStart.
Proof.
intros D start Hit Lsn Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct creation_rest_heap_checks as(Writers&Init&First&Entry&Main&Obs).
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _(YfuC fin sn mid Lsn Run)))as At.
destruct(Ydct start mid YhIN YLO M(Yae _ _ _ D)Writers Init Entry Main First Obs At)as(hp&H&_&Bound&_).
exists hp;exact(conj H Bound).
Qed.
 
Import Qb5I Q0s QAK QQz QxL QPa QbU QMF QaU.
Lemma YhIP f:Yz1 f=finish_stack ->f=strlit "stack_push".
Proof.
unfold Yz1;destruct(YevG f);[discriminate|];destruct(Ydx YevD f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "memcpy"));[discriminate|];destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhIQ f:Yz1 f=finish_copy ->f=strlit "memcpy".
Proof.
unfold Yz1;destruct(YevG f);[discriminate|];destruct(Ydx YevD f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|].
destruct(bool_decide(f=strlit "memcpy"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhIR f:Yz1 f=finish_exception ->f=strlit "frame_exception".
Proof.
unfold Yz1;destruct(YevG f);[discriminate|];destruct(Ydx YevD f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"));[discriminate|].
destruct(bool_decide(f=strlit "frame_exception"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|discriminate].
Qed.
 
End Qbwf.
Module Qbwg.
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
Import Qqz QU6 Qdb QbP Qhr QT QyS Qag Qa2 Qe5 Qf5 Qcv Qbwe QJA Qv3 QZ QbD Qap QaF Qbwf QQ QA5 ProtectedGlobal Qce QJ Qac Qby QN Qa8 Qgx Qay Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation key:= (strlit "frame_mem_ptr").
Definition YhIS(p:prog 64):=forall(s t:S)ex,code s=Yh ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Lemma YhIT k sh e p:YhIS p ->YhIS(Dec k sh e p).
Proof.
intros IH s t ex C Run.
destruct(YhIH _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(x&u&_&_&Body&G).
rewrite G;exact(IH(set_var k x s)u ex C Body).
Qed.
Lemma cursor_seq p q:@ProtectedGlobal.global_frame key HostMemory.HostMemory p ->YhIS q ->YhIS(Seq p q).
Proof.
intros K IH s t ex C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:E in Run.
- injection Run as -> ->;exact(K _ _ _ C E).
- rewrite(IH u t ex(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Run);exact(K _ _ _ C E).
Qed.
Lemma YhIU:YhIS Qcv.finish_body.
Proof.
change(YhIS(Yi guestFn_finish_child));rewrite finish_body_shape.
do 11 apply YhIT.
apply cursor_seq;[exact(fun s t r C E=>YhIL s t r C E)|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq.
- refine(YbI _ _(Ybx key 14)_ _);vm_compute;reflexivity.
- change(YhIS Yi6);intros s t ex C Run.
exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)s t ex C Run).
Qed.
Lemma YhIV: @ProtectedGlobal.global_frame key HostMemory.HostMemory YwS.
Proof. refine(YbI _ _(Ybx key 8)_ _);vm_compute;reflexivity. Qed.
Lemma YhIW {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya5 t ev rec ->evaluate(YwS,s)=(None,t) ->YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall i,i=24 \/i=32 \/i=40 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YnS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros j H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YhIX(start x en z y:S)child rec p r kind m tail:YbS start x ->YrH x en child rec p r kind m tail ->Yka x en ->mapped en ->
((exists rv,evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z) \/exists ex h u,evaluate(Qcv.finish_body,en)=(Some(Exception(strlit "EvmErr")ex),z) /\
Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->exists fp,FLOOKUP(globals y)key=Some(ValWord fp) /\w2n(Yaa(memory x)rec 56)<=w2n fp.
Proof.
intros(c&rc&rest&rt&st& ((Ec&Rc&_) &_) &_&Sp&_&_&_&old&Fp&PBuf)
((E&R&Chain) &_&_&Fr&Lo&Gap&_&_&_&_&Cur&_) (High&Keys&_)M[(rv&Call&End)|(ex&h&u&Call&H&Catch&U)].
- exists(Yaa(memory x)rec 56);split;[|lia].
rewrite(f_equal globals End:globals y=globals z),(proj1(YgA2 en z rec rv(proj1 M)Cur Call)).
unfold Yaa;rewrite High;[reflexivity|].
change(w2n Yz)with scratchStart;rewrite Yq by(pose proof(w2n_lt child);lia);lia.
- unfold YF in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(YlC _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(Yg12 _ _ _ _ _ _ _ PBuf)as(_&_&_&Bound&_).
exists old;split;[|exact Bound].
assert(C:code h=Yh)by(rewrite(f_equal code H:code h=code z);exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))).
rewrite(f_equal globals U:globals y=globals u),(YhIV h u None C Catch),(f_equal globals H:globals h=globals z),
(YhIU en z ex(proj1 M)Call),Keys by(cbn;tauto);exact Fp.
Qed.
End Qbwg.
Module Qbwh.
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
Import QkF QbrY QbXN Qp6 Qwc Qqz Qbwd Qbwg Qbfx QU6 Qdb QY Qhr Qfa Qcv QhU QmY QZ QcW FrameIterationWork Qba QaD Qa1 QQ QbO Qcr Qce QJ Qac Qby QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhIY(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbS start x ->YTj start y ->w2n msg+176<=scratchStart ->Yh8H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->YbP(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka x en ->YrH x en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->forall i,i=24 \/i=40 ->Yj z p i=Yj en p i) ->YbS start y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Small Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y9r head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YoD x mid en(YmE x mid Eq)
(YoD mid ep en Prot(YmE ep en Same)))as Protection.
destruct(YYN start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YQ _ _ _ _ Epi Mid)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Cursor:exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n(Qby.Yaa(memory x)rec 56)<=w2n fp).
{ refine(YhIX start x en z y child rec p r kind m tail Bank Parent Protection Me _).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- left;exists rv;exact(conj Call(eq_trans End Back)).
- right;exists exn,h,u;exact(conj Call(conj H(conj Catch(eq_trans End U)))). }
assert(Return:forall result,evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->YbS start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&Len&_).
assert(St:Ycl y).
{ pose proof Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcE y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Cells.
destruct(Ygle en z y p r bs tx msg fence first Small(YQ _ _ _ _ Call Me)St Suffix Exit)as(((Act&Cur&Stack) &Obs&_) &_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
refine(YhIG start x y child rec p r tail Bank Next Chain Act Cur _ Cursor _).
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yz)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia.
- intros i I;change(Yj y p i=Yj x p i).
transitivity(Yj z p i).
+destruct Suffix as[Ez|(h&u&H&Catch&U)].
*exact(f_equal(fun st:S=>Yj st p i)Ez).
*assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YQ _ _ _ _ Call Me)).
assert(StU:Qce.Ya5 u p r).
{ change(Qce.Ya5(Yl u)p r);rewrite<-U;exact(conj Act(conj Cur Stack)). }
exact(eq_trans(f_equal(fun st:S=>Yj st p i)U)
(eq_trans(proj2(proj2(YhIW h u p r Mh Fr Gap StU Catch))i I) (f_equal(fun st:S=>Yj st p i)H))).
+transitivity(Yj en p i).
*destruct I as[->|[->| ->]];[apply Cells;auto|exact Len|apply Cells;auto].
*apply(proj1 Protection);change(w2n Yz)with scratchStart.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbwh.
Module Qbwi.
Import Qcz QdD.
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
Import QIx QblR QbbB QbjG Qbs2 Qbs3 Qp6 Qwc Qlw Q8Y Qqz QbwO Qbwc Qdb Qar QT Qan QcW FrameIterationWork Qba QaD Qa1 QQ Qa6 Qab Qai QJ Qaa QN QG QdX.
Import QkF Qbwh QbwP QU6 Qhr Qcv QhU QmY Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhIZ input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YAA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeA bs tx msg fence first pre ->YTj start post ->w2n msg+176<=scratchStart ->evaluate(YU,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbP(dec_clock pre)post j ->YbS start post/\YtP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Next Small Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh9F input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
enough(Callbacks: (forall mid ep en z result child rec p r kind m tail,reached YU(dec_clock pre)Ybu mid ->Yl mid=Yl pre ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu mid YfN ep ->Yl en=Yl ep ->reached YfN ep Qcv.finish_body en ->mapped en ->G en ->Yka pre en ->YrH pre en child rec p r kind m tail ->evaluate(Qcv.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Y8X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z p)).
{ assert(Y:YbS start post).
{ refine(YhIY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Next Small Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj2(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
split;[exact Y|].
refine(YhHr start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Before After Low Addr Bank Y Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj1(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh9E bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgsY bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YgG pre mid en tx msg(Ygw pre mid tx msg X)
(YgG mid ep en tx msg Restore(Ygw ep en tx msg Same)))as Calls.
refine(YhIF input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgYi pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qbwi.
Module Qbwj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qd2 Qn9 QZ Qap QfQ Qbk QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Definition YOZ(ev rec p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Theorem YhIa {F}(x y:state 64 F)ev rec:YH ev ->Ycu y ev rec ->
(forall p,YOZ ev rec p ->memory y p=memory x p) ->
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_&
(Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Kp.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold YOZ;rewrite Off by lia;lia).
assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w c) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold YOZ;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold YOZ;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold YOZ;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End Qbwj.
Module Qbwk.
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
Import Qbwj QbP Qhr Qag Qe5 Qf5 QZ QbD Qap QaF QQ Qce QN Qgx Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhIb(ev rec p:word 64):=YOZ ev rec p \/w2n p=w2n ev+8 \/w2n p=w2n ev+232.
Lemma YhIc {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya5 t ev rec ->evaluate(YwS,s)=(None,t) ->YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,YhIb ev rec a ->memory t a=memory s a.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YnS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros p H;unfold YhIb,YOZ in H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
End Qbwk.
Module Qbwl.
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
Import Qb6 Q96 Qbar QY QU QmG QZ Qap QfQ QnW QRV Qd6 QQ QVl QeN QN Qaq Qb9j Qb9k QbS5 Qbck QbNr Qbkd Qkk Qae Qbh Qm3.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhId(u t:S)parent(hp:word 64):Prop:=
(forall b len,Yev t parent b len ->Yev u parent b len \/w2n hp<=w2n b) /\
exists l,Yj u parent 88=panSem.Word l/\Yj t parent 88=panSem.Word l/\
forall top,Yo t top ->YgEU u t l(w2n hp)top.
Theorem YhIe(u t:S)cursor child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,t) ->Yg0w u ->Yo u cursor ->YhId u t parent cursor ->Ygv0 u t bs tx msg fence first parent cursor.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run Big H(Del&l&Slot&End&Origin).
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf8Q u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgXr u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
assert(cursor=hp)by(unfold Yo in H;rewrite Ptr in H;now injection H);subst cursor.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:Ygq t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YqZ u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf8M u t None _ _(proj1 M)Run);cbn;auto. }
split;[exact Del|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as<-.
destruct(Origin top P data cap Data Size Small)as[(D0&C0)|(Low&Fit&Wide&Large)].
- left;auto.
- right;split;[exact Low|split;[exact Wide|]].
destruct Large as[Large|Tiny].
+exact(proj2(YgdN u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap)
(proj1 L)Post Low ltac:(lia)Fit)).
+exfalso;destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d&_&_&Q& (W&_) &_) &_).
rewrite Slot in Q;injection Q as<-.
exact(Big parent(proj1(proj1 I))l d Slot W Tiny).
Qed.
End Qbwl.
Module Qbwm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmH QxY QbvB QbRD Q8Y Qgq Qh5 Qn9 QZ QfQ QbV QaF QbO Qbk QwS Qce QeN QN Qa8 Qi1 Qae QoS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import QbvD Qbfx Qbwk Qbwj Qqz Qdb QQ QY Qap Qad Qb0 Qcr QXS QjN Qes Qbwl QbS5 Qac Qfa Qhr.
Definition YhIf(s z:S)ev(hp:word 64):Prop:=forall b len,YcJ z ev b len ->YcJ s ev b len \/w2n hp<=w2n b.
Lemma YhIg(s z:S)ev hp last:Yo z last ->YhId s z ev hp ->YhIf s z ev hp.
Proof.
intros Hp(Del&v&Pre&Post&Vec)b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec last Hp b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8.
Qed.
Lemma YhIh(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Yvp start s bs tx msg fence first ->Yvp start t bs tx msg fence first ->YaM s child top((ev,rec)::tail) ->Yka s en ->YeA bs tx msg fence first s ->YrF s ->Yo s hp ->w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\
evaluate(YwS,h)=(None,u) /\Yl t=Yl u) ->YIo en z ev rec bs tx msg fence first ->YhIf s z ev hp ->YrF t.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR)
(((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt) &_)Current(High&_)Read Old Hp Low M End Exit Origin.
pose proof(proj1 Post)as(E&R&_).
destruct(YaN _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycl t).
{ exists e,q;exact(conj Fr(conj(YcE t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
destruct(Ygle en z t ev rec bs tx msg fence first Low M St End Exit)as((New&Obs&_) &_).
pose proof New as(A&B&_);unfold YF in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(YlC s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((l&X0) &_).
refine(ordered_pop s t c r ev rec tail root stack bs tx msg fence first hp Current Nest(proj1(proj2 X0))Old Read(CR c r _ Current)Hp New _ _).
- pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
change(w2n Yz)with scratchStart in High.
pose proof(YcE t ev rec Post).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros a(Hit&Diff);rewrite(Obs a(conj Hit Diff));apply High.
destruct Hit as[(i&I& ->)|Above];[rewrite Yq by lia|];lia.
- intros b len Alloc;apply Origin.
refine(proj1(YhIa z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya5 u ev rec)by(change(Ya5(Yl u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhIc h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
Qed.
End Qbwm.
Module Qbwn.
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
Import QSf QblR Qbwk QY Qhr QfQ QaF QQ QbO Qce Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition return_view(s:S)ev rec:Prop:=exists(z:S)l,Ycu z ev rec/\Yj z ev 88=panSem.Word l/\YCH z ev rec l/\
forall a,YhIb ev rec a ->memory z a=memory s a.
Lemma YhIi(s t:S)ev rec:
(forall a,YhIb ev rec a ->memory t a=memory s a) ->return_view t ev rec ->return_view s ev rec.
Proof.
intros Keep(z&l&F&Slot&Bank&Words).
exists z,l;refine(conj F(conj Slot(conj Bank _)));intros a W;rewrite Words,Keep by exact W;reflexivity.
Qed.
Lemma YhIj(start y z:S)bs pl rows n bo arr tx log buf address msg fence first lo:YAA bs pl rows n bo arr tx log buf address msg fence first lo start y ->
(Yl y=Yl z \/exists(h u:S),mapped h/\Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl y=Yl u) ->forall ev rec,YF z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros(((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YF z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,YhIb e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YF;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya5 u e r)by(change(Ya5(Yl u)e r);rewrite<-Y;exact St).
destruct(YhIc h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YF;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YF in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
End Qbwn.
Module Qbwo.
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
Import QcI Qb4M QfM Q6P QbRc QDN Qar QY QbQG Qn9 QaF QaD Qxn QN Qaq Qae Qbo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhIk(x y:state 64 F)ev:Prop:=
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Lemma YhIl(en u:state 64 F)ev hp stop:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YF en ev ->YF u ev ->table_heap_frame en u hp stop ->
(forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) ->
(exists ws item,YaC en ws item) ->YhIk en u ev ->Good en ->Good u.
Proof.
intros Before After A Ev Step Keep(ws&item&Old) (Alloc&Header) ((Logs&Active) &Clear&Capacity).
pose proof Step as[Ptr Hb Align Span BG TG D B0 Words].
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;now right).
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;change(YF u ev)in Ev;unfold YF in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
exact(Ytw en u bs tx msg fence first owns hp stop R Step).
- intros e Ae;rewrite(Id e Ae).
destruct(YK9 en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y3O u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+exact(YwG en u hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Step J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(w&q&b&len&c&k&Cache&Hit&Rest).
assert(New:YaC u ws item).
{ destruct Old as(h&H&Al&Max&Low&R).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj Low _)))).
refine(Yiz en u _ stop ws item R(proj1 Span)_ D B0 _).
- apply Keep;now left.
- intros b0 n0 p Seg Fit;apply Words.
pose proof(Yk3 en _ ws item Low R b0 n0 Seg)as(_&_&End).
unfold YB in Fit;lia. }
destruct(live_cache_unique u ws item w q New Cache)as(-> & ->).
apply(Clear ev A);exists ws,item,b,len,c,k;exact(conj Old(conj(Alloc b len Hit)Rest)).
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qbwo.
Module Qbwp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbwj Qbwo QY QZ Qap QfQ QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Definition YhIm(ev rec l p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n l+24/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Lemma YhIn {F}(x y z:state 64 F)ev rec l:YH ev ->Ycu z ev rec ->Yj z ev 88=panSem.Word l ->
(forall p,YOZ ev rec p ->memory z p=memory y p) ->
(forall p,YhIm ev rec l p ->memory y p=memory x p) ->YhIk x y ev.
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_&
(Lo&ON&NK&KT&TE) & (v0&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Slot0 Post Kp.
rewrite Slot0 in Read;injection Read as<-.
specialize(Head l Slot0).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Read:Yj y ev 88=panSem.Word l).
{ unfold Yj;rewrite<-Post by(unfold YOZ;rewrite Off by lia;lia);exact Slot0. }
assert(InitY:Yj y ev 136=panSem.Word tab).
{ unfold Yj;rewrite<-Post by(unfold YOZ;rewrite Off by lia;lia);exact Init. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold YhIm;rewrite Off by lia;lia).
assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w c) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold YhIm;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold YhIm;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite InitY in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold YhIm;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End Qbwp.
Module Qbwq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbS5 QaMd QY QT Qag QU Qcc QmG Qap QaF QaP Qds QQ QYV Qzg Qab Qaf Qb9m QJ Qbu Qac Qah Qkx Qlk QaMW QN QaQ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Theorem YhIo {F}(start s t:state 64 F)parent hp l(P:footprint):mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->
(forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydb start Yp2 s ->YiY s parent P ->Yj s parent 88=panSem.Word l ->evaluate(Yp2,s)=(None,t) ->forall stop,Yo t stop ->YgEU s t l(w2n hp)stop.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Slot Run.
set(I:=fun u:state 64 F=>YiY u parent P/\Yj u parent 88=panSem.Word l/\
forall h,Yo u h ->YgEU s u l(w2n hp)h).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->I x ->I y).
{ intros x y Data(Owned&L&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem.
split;[exact(Yf8X x y parent P Mem Owned)|split;[unfold Yj;now rewrite Mem|]].
intros h H;unfold Yo in H;rewrite(f_equal snd Data:globals y=globals x)in H.
apply(YgEW s x y l _ h h(Keep h H)(N.le_refl _));intros;unfold Yj;now rewrite Mem. }
enough(Post:I t)by exact(proj2(proj2 Post)).
refine(YbMj Ydb start I Yaah YOS Same eq_refl _ s None t At(conj Initial(conj Slot(fun h _=>YgEV s l _ h)))Run Logic.I).
unfold YOS,Yaag;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&SlotX&Origin)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yi guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydb start(Yi guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf8W start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf8U en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|split].
*unfold Yj;rewrite(Cells _ Pub);exact SlotX.
*intros stop Pt.
refine(YgEX s en z parent l(w2n hp)cursor stop(fun _=>False)entry rv
Mx Fr Earg Lg SlotX Ord _(Origin cursor H)Pt Body).
destruct Owned as(l0&data&n&cap&L&V&Low&Gap&Pos&Fit&Span&_).
rewrite SlotX in L;injection L as<-.
exists data,n,cap;refine(conj H(conj Hi(conj V(conj Pos(conj Fit(conj Low(conj Gap(conj Span _)))))))).
intros a Bad;contradiction.
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Ynd 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCt F _ Yy(fun _=>false)_ _ _ x z r(YP _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qbwq.
Module Qbwr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbk1 QY QT QU QXR QzS QAT QZ Qap QQ Qab Qac Qkk QN QyQ Qb9k Qae QkH QPf Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Theorem YhIp {F}(s t:state 64 F)ev tab keys nodes ord cap size stride hp rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->YmV s tab keys nodes ord cap size stride ->YrW tab keys nodes ord ev stride cap ->Yj s ev 136=panSem.Word tab ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
(forall base len,Yev t ev base len ->Yev s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
Proof.
intros M Fr Dst R(O1&O2&O3&O4&O5)Pub H Al Max Run.
set(P:=fun x:state 64 F=>
(forall base len,Yev x ev base len ->Yev s ev base len \/w2n hp<=w2n base) /\
(forall a,w2n tab+88<=w2n a ->memory x a=memory s a) /\
exists h,Yo x h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz).
enough(Post:P(Yl t))by exact(conj(proj1 Post)(proj1(proj2 Post))).
refine(YbkP s P(proj1 M)_ t rv Run _).
2:{ split;[intros;now left|split;[intros;reflexivity|exists hp;exact(conj H(conj Al(conj(N.le_refl _)Max))) ]]. }
intros entry finish v At Set_(Origin&Old&cursor&Ptr&A&Gain).
destruct(YbkV s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(Yf9A s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory finish a=memory entry a).
{ intros a Above;apply(Yf7n entry finish tab keys nodes ord key a cap size stride(Word val)v Re Me T K V Set_);
[change(w2n Yz)with scratchStart;lia|unfold YFl,Yth;repeat split;right;lia]. }
assert(High:w2n tab+88<=w2n(ev+n2w 136)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Slot:Yj entry ev 136=Word tab)by(unfold Yj;rewrite<-Pub;exact(Old _ High)).
assert(Slot':Yj finish ev 136=Word tab)by(unfold Yj;rewrite Keep by exact High;exact Slot).
split.
- intros b len Seg.
destruct(Ygtu entry finish tab keys nodes ord key ev cursor cap size stride(Word val)v
Re Me T K V Set_ Ptr Slot Slot' b len Seg)as[Prev|New];[exact(Origin b len Prev)|right;lia].
- split.
+intros a Above;exact(eq_trans(Keep a Above)(Old a Above)).
+destruct(Yf8P(Yi guestFn_htab_set)entry finish cursor _ ltac:(vm_compute;reflexivity)Me Ptr A(proj2 Gain)Set_ Logic.I)as(top&Pt&Aligned&Span).
exists top;refine(conj Pt(conj Aligned _));lia.
Qed.
End Qbwr.
Module Qbws.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbS5 QaMd QY QT Qag QU Qcc QmG Qap QaF QaP Qds QQ QYV Qzg Qab Qaf Qb9m QJ Qbu Qac Qah Qkx Qlk QaMW QN QaQ Qae Qad Qbwl Qbwq Qbwr Qb9k QfQ QbA2 QDA QEM QeN Qkk QAT QZ QyQ.
Import SourceSemantics.
Import Qbvc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem YhIq(start s mid en t:state 64 HostMemory.HostMemory)parent previous hp dst rv:mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->reached Ydb start Yp2 s ->mapped s ->Yo s hp ->aligned 3 hp ->Ycu s parent previous ->evaluate(Yp2,s)=(None,mid) ->
(forall a,a<>(parent+n2w 96)%w ->memory en a=memory mid a) ->globals en=globals mid ->memaddrs en=memaddrs mid ->mapped en ->Ya en(strlit "dst")dst ->Yj en parent 136=panSem.Word dst ->evaluate(Yi guestFn_htab_union_into,en)=(Some(panSem.Return rv),t) ->YhGW t parent/\YhId s t parent hp.
Proof.
intros M Fr Ev H Max At Ms Hs Al(tab&k&n&o&cap&size&stride&Sl&Ready&Order&Own&Gap&Above&_)Loop Store G D Me Dst Target Union.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Own as(l&data&count&c&Slot&Vec&Low&End&Pos&Fit&Room&Sep).
specialize(Above l Slot).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y5m s parent hp tab k n o cap size stride Hs Ready Order)as Band.
assert(Safe:forall a,YxY s tab parent a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|A]];try(rewrite Off by lia;right;lia);specialize(Band a A);lia. }
destruct(Yf9z start s mid parent hp(YxY s tab parent)M Fr Ev H Max Safe(or_introl eq_refl)At Own Loop)as(_&Keep).
assert(High:forall a,YxY s tab parent a ->memory en a=memory s a).
{ intros a Cell;rewrite Store;[exact(Keep a Cell)|].
intro E;subst a;destruct Cell as[Eq|[Eq|A]].
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- specialize(Band _ A);rewrite Off in Band by lia;change(w2n hp<=scratchStart)in Max;lia. }
assert(SlotE:Yj en parent 136=panSem.Word tab)by(rewrite<-Sl;apply High;right;now left).
rewrite SlotE in Target;injection Target as<-.
destruct(Yf8P Yp2 s mid hp None ltac:(vm_compute;reflexivity)Ms Hs Al Max Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(He:Yo en cursor)by(unfold Yo;rewrite G;exact Ptr).
assert(Re:YmV en tab k n o cap size stride).
{ refine(YUN s en tab k n o cap size stride Ready _ _ _).
- rewrite D;exact(proj1(evaluate_invariants _ _ _ _ Loop)).
- intros low(h&Ph&B);unfold Yo in Hs;rewrite Hs in Ph;injection Ph as<-.
exists cursor;split;[exact He|lia].
- intros;apply High;right;now right. }
destruct(YhIp en t parent tab k n o cap size stride cursor rv Me Fr Dst Re Order SlotE He Align(proj2 Span)Union)as(Origin&Upper).
split.
{ refine(YhGX t parent tab k n o cap size stride _(proj1(Yf7p en t tab k n o cap size stride rv Me Dst Re Union))).
unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact SlotE. }
split.
- intros base len Seg;destruct(Origin base len Seg)as[Prev|New];[left|right;lia].
refine(YBY s en parent tab base len Sl _ _ Prev).
+apply High;right;now left.
+intros i I;apply High;right;right;left;rewrite Yq by(pose proof(w2n_lt parent);cbn in I;lia);cbn in I;lia.
- exists l;split;[exact Slot|split].
+unfold Yj;rewrite Upper by(rewrite Off by lia;lia);rewrite<-Slot;apply High;now left.
+intros top Pt.
destruct(Yf8P(Yi guestFn_htab_union_into)en t cursor _ ltac:(vm_compute;reflexivity)Me He Align(proj2 Span)Union Logic.I)as(h&Ph&_&Grow).
unfold Yo in Ph,Pt;rewrite Pt in Ph;injection Ph as<-.
refine(YgEW s mid t l _ cursor top _(proj1 Grow)_).
*refine(YhIo start s mid parent hp l(fun a=>a=(parent+n2w 88)%w)M Fr Ev H Max _ eq_refl At _ Slot Loop cursor Ptr).
-- intros a ->;right;rewrite Off by lia;lia.
-- exists l,data,count,c;refine(conj Slot(conj Vec(conj Low(conj End(conj Pos(conj Fit(conj Room _))))))).
intros a Eq;apply Sep;now left.
*intros i I;unfold Yj;rewrite Upper by(rewrite Yq by(pose proof(w2n_lt parent);lia);lia).
apply Store;intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbws.
Module Qbwt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qmf QaB QbS5 Qbwl Qbws QaMd QY QpU QT Qag Q87 Qcc QmG Qap QfQ Qak QaF Qds QQ Qab QaE QqQ Qaf QJ Qby Q3X Qkk Qlk QN Qat QaQ QhO Qae Qay Qad Qbvc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match YvD with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhIr(start s t:S)parent previous hp rv:mapped start ->YH parent ->YF start parent ->Yo start hp ->w2n hp<=w2n Yz ->reached Ydb start YUJ s ->Yo s hp ->aligned 3 hp ->Ycu s parent previous ->evaluate(YUJ,s)=(Some(panSem.Return rv),t) ->YhGW t parent/\YhId s t parent hp.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfSd _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfSd _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfSd _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfSd _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yp2 YvD,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydb start(Seq Yp2 YvD)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(Ydv Yp2 YvD _ _ _ ltac:(intros a b v E;exact(YfT Yp2 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcO _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ymw Ydb=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL8 _ _ _ _ _ _(YdC mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaD union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Ypj in End;subst u4.
destruct(YaL YI union_site b)as(j&W).
destruct(YCf _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yi guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YP _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydb start(Yi guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf9s start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply Qby.loaded_word. }
assert(Fe:Ycu entry parent previous).
{ refine(Yns s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhIq start entry mid en fin parent previous hp dst val M Fr Ev Hp Hi ALoop Men H Al Fe Loop Cell Ge De(path_mapped _ _ _ _ M AUbody)D Target Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
unfold YhGW,YhId,Yev,YgEU,Yj,Yo in Post|-*.
rewrite Mt,Gt;exact Post.
Qed.
End Qbwt.
Module Qbwu.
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
Import Qmf QbS5 Qbwl Qbwt QsL QY QT QU QmG QZ Qap QfQ QbDC QQ Qs5 Qab QaE Qbl QJ QaS Q3X QeN Qkk Qaa QN Qy7 Qat QbDD QLT QhO Qae Qbf Qad Qbvc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhIs(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yo s hp0 ->w2n hp0<=w2n Yz ->aligned 3 hp0 ->Ycu s parent prec ->evaluate(Ydb,s)=(None,t) ->YhGW t parent/\YhId s t parent hp0.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbNa Ydb s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=Yax0 s child)in*;change(evaluate(Yi guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,Yax0;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfSb en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycg en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yn _ _ _ _ _ _ Visit At)as Au.
destruct(YfST s u parent child YUJ(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbD _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YAZ parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YAZ parent(parent+n2w 136)%w/\YAZ parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals u))by(intros low Lw;unfold YaJ in*;rewrite G;exact Lw).
assert(KO:forall a,Yed s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfSY s parent prec hp0 a(YeM _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(Yns s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yo u hp0)by(unfold Yo;rewrite G;exact H0).
destruct(YhIr s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as(Extent&Del&l&Slot&End&V).
assert(Post:YhId s last parent hp0).
{ destruct Pk as(tab&keys&nodes&ord&cap&size&stride&Sl&_& (_&_&_&_&Top) &_).
split.
- intros b len Seg;destruct(Del b len Seg)as[Old|New];[left|now right].
refine(YBY s u parent tab b len Sl(Keep _(proj1 H136))_ Old).
intros j J;apply Keep,Num;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia).
cbn in J;intuition lia.
- unfold Yj in Slot;rewrite Keep in Slot by exact(proj2 H136).
exists l;split;[exact Slot|split;[exact End|]].
assert(K:forall i,List.In i[0;8;16] ->Yj u l i=Yj s l i).
{ intros i I;apply KO;right;exists l;split;[exact Slot|exists i;auto]. }
intros top H d c D C Small;specialize(V top H d c D C Small).
rewrite(K 0 ltac:(cbn;auto)),(K 16 ltac:(cbn;auto))in V;exact V. }
split;[unfold YhGW,Yev,Yj,Yo in Extent|-*;cbn[set_locals memory globals];rewrite Mz,Gz;exact Extent|].
unfold YhGW,YhId,Yev,YgEU,Yj,Yo in Post|-*.
cbn[set_locals memory globals];rewrite Mz,Gz;exact Post.
Qed.
Theorem YhIt(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yo s hp0 ->w2n hp0<=w2n Yz ->aligned 3 hp0 ->Ycu s parent prec ->evaluate(Ydb,s)=(None,t) ->YhId s t parent hp0.
Proof.
intros M Fr Gap Ev Ch H Max Al Full Run.
exact(proj2(YhIs s t parent prec hp0 child M Fr Gap Ev Ch H Max Al Full Run)).
Qed.
End Qbwu.
Module Qbwv.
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
Import Qb6 Q96 Qbar QY QU QmG QZ Qap QfQ QnW QRV Qd6 QQ QVl QeN QN Qaq Qb9j Qb9k QbS5 Qbck QbNr Qbkd Qkk Qae Qbh Qm3 Qbwu Qbvc Qbwl Qn9 QaR Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhIu(s t:S)bs tx msg fence first parent:Prop:=forall b len,YcJ t parent b len ->24<=len ->YcJ s parent b len \/
(w2n msg+176<=w2n b/\ exists owns,Y7 t bs tx msg fence first owns/\owns b len).
Lemma YhIv(s u t:S)bs tx msg fence first parent:YhIu s u bs tx msg fence first parent ->Yb8 u t bs tx msg fence first ->
(forall b len,YcJ t parent b len ->YcJ u parent b len) ->YhIu s t bs tx msg fence first parent.
Proof.
intros R P B b len A Size.
destruct(R b len(B b len A)Size)as[Old|(Low&owns&Rt&O)];[now left|].
right;split;[exact Low|exists owns;exact(conj(P owns Rt)O)].
Qed.
Theorem YhIw(u t:S)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,t) ->YhIu u t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf8Q u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgXr u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:Ygq t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YqZ u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf8M u t None _ _(proj1 M)Run);cbn;auto. }
destruct(YhIs u t parent previous hp child M Fr Above(proj1(proj1 I))Ch Ptr Limit Al Pk Run)as(Extent&Del&l&Slot&End&Origin).
intros b len Alloc Size.
destruct Alloc as[Rel|(v&cap&V&Data&Cap&Small&Heap& ->)].
- destruct(Del b len Rel)as[Old|New];[left;now left|right].
exact(YgdN u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b len(proj1 L)Post New Size(proj2(Extent top P b len Rel))).
- rewrite End in V;injection V as<-.
destruct(Origin top P b cap Data Cap Small)as[(D0&C0)|(New&Fit&_)].
+left;right;exists l,cap;auto 8.
+right;exact(YgdN u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b(8*cap)
(proj1 L)Post New Size Fit).
Qed.
End Qbwv.
Module Qbww.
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
Import Qb6 Q96 Qbar QY QU QmG QZ Qap QfQ QnW QRV Qd6 QQ QVl QeN QN Qaq Qb9j Qb9k QbS5 Qbck QbNr Qbkd Qkk Qae Qbh Qm3 Qbwu Qbvc Qbwl Qn9 QaR Qad Qbwv Qbwm.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhIx(s t:S)parent(hp:word 64)bs tx msg fence first:Prop:=forall b len,YcJ t parent b len ->YcJ s parent b len \/
(w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\
exists owns,Y7 t bs tx msg fence first owns/\owns b len)).
Lemma YhIy(s t:S)parent hp bs tx msg fence first:YhIf s t parent hp ->YhIu s t bs tx msg fence first parent ->YhIx s t parent hp bs tx msg fence first.
Proof.
intros O R b len A.
destruct(classic(YcJ s parent b len))as[Old|New];[now left|right].
split;[destruct(O b len A);tauto|intro Size;destruct(R b len A Size);tauto].
Qed.
Lemma YhIz(s u t:S)parent hp bs tx msg fence first:YhIx s u parent hp bs tx msg fence first ->Yb8 u t bs tx msg fence first ->forall b len,YcJ u parent b len ->YcJ s parent b len \/
(w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\
exists owns,Y7 t bs tx msg fence first owns/\owns b len)).
Proof.
intros O P b len A;destruct(O b len A)as[Old|(Low&R)];[now left|right].
split;[exact Low|intro Size].
destruct(R Size)as(H&owns&Rt&Own);split;[exact H|exists owns;exact(conj(P owns Rt)Own)].
Qed.
Lemma YhJ0(s t:S)parent hp bs tx msg fence first:YhIx s t parent hp bs tx msg fence first ->YhIf s t parent hp.
Proof. intros O b len A;destruct(O b len A)as[Old|(Low&_)];auto. Qed.
End Qbww.
Module Qbwx.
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
Import Qbfx QY QyS Qag Qa2 QU Qcc Qpz Qv3 QmG QZ Qap QbU Qbt QaF QJv QQ QxF Qrq QJ QoD Qm3 QN Qy7 QQ3 QbX QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb6.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Let keys:=strlit "ev"::strlit "cur_cont"::Yyc.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJ1(s t:S) (parent prev:word 64) (Gap:w2n prev+104<=w2n parent):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->Yw0 s scratchStart(w2n prev) ->evaluate(Yso,s)=(None,t) ->Yb8 s t bs tx msg fence first.
Proof.
intros Fr M End Range Run owns Rt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydfz s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Yi0 s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply K;now left.
Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJ2(s t:S)parent r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yi6,s)=(r,t) ->Yb8 s t bs tx msg fence first.
Proof.
intros M Fe Ev Run owns Rt.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Yi0 s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply HK;lia.
Qed.
End Dispatch.
End Qbwx.
Module Qbwy.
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
Import QbwT Qbwp Qbwm Qbwj Qbwk Qbwo Qbwn QY QyS Qag QU QUT Qcc Qcv Qpz Qv3 Qap QbU Qbt QaF QJv QQ Qrq QJ Qac QN QcJ Qbww Qb6 Qbwx.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhJ3(en s last origin:S)result parent prev child empty hp bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcv.finish_body en Yd5 s ->YH parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yd5,s)=(Some result,last) ->return_view last parent prev ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=YjF) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yzs)) ->reached Qcv.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhIx origin v parent hp bs tx msg fence first) ->YhIx origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch View Account.
assert(Split:exists t r,evaluate(Yi7,s)=(r,t) /\
((r=None/\evaluate(Yi6,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yi7 Yi6,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yi7,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Ymv Yi6 ltac:(unfold Ymi;cbn[List.In];tauto)t last exn(proj1(YQ _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhI6 Qcv.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
assert(Keep:forall q,YhIb parent prev q ->memory last q=memory v q).
{ intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
pose proof Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YQ _ _ _ _ Run M)as Mt.
refine(Yg3 Yi6 t q(proj1 Mt)_(Yi6,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax8 as(Calls&Glob&Checked).
apply(YBO _ _ _ _ _ _(proj1 Mt)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhIb,YOZ in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
}
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow(YhIi v last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhIk v last parent).
{ refine(YhIn v last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhIm in W;unfold YOZ;lia. }
intros b len Alloc.
refine(YhIz origin v last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(YeO v t last _ _ _ _ _(Ya4 v t _ _ _ _ _ Frame)_).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|intros owns Rt;exact Rt].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhJ2 _ _ _ _ _ t last parent _(YQ _ _ _ _ Run M)Fr Ev Release).
Qed.
End Qbwy.
Module Qbwz.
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
Import Qb4M QY QyS Qa2 QTn Qap QakK QnW QQ QTD Qhy QRG QbDZ QN Qbo Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YhJ4 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->exists hp top,table_heap_frame s t hp top/\
forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Fr Ix Zero Run.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists hp,top;split.
2:{ intros k I;refine(YbI k _(Ybx k 8)YoJ _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yqj;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yz)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
End Qbwz.
Module Qbx0.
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
Import QY Qei QSf Qbwp Q8Z Qgk QT QZ Qap QaF QaU QaZ QQ QdH QdZ Qce QJ Qzh Qkz QN Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhJ5(s t:S)ev rec l r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->w2n rec+104<=w2n ev ->Ylj s ev rec ->YCH t ev rec l ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->forall p,YhIm ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Bank Width Run Flow p Small.
unfold YhIm in Small.
specialize(Side base cap B Cap);unfold Yiw,Ybj in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- assert(Same:forall i,i=8 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
- destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold YlI;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
specialize(Bank base cap);rewrite !Same in Bank by auto;specialize(Bank B Cap).
apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YlI;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhJ6(s t:S)args ev rec l r:mapped s ->YH ev ->Ya5 s ev rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->YCH t ev rec l ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall p,YhIm ev rec l p ->memory t p=memory s p.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Place Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhJ5 en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhJ5 en z ev rec l _ M Fr Ev Stack Bound Bank Place Width Body eq_refl).
Qed.
End Qbx0.
Module Qbx1.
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
Import QSf QcI Q6P Qbwp Qbwj Qbwz Qbwo Qbx0 Q8Z QbiE QbVp Qar QY QyS Qa2 Q7a QBr Qv3 QZ Qap QfQ QnW QaD QaZ Qbn QQ QXc QxF Qrq QbDZ QN QEL Qae QQ4 Qbwk Qbwn.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhJ7(s t:S)p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec ->
(exists ws item,YaC s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow(z&l&Pz&Slot&Place&Post)Old G.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhJ4 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YfTU s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Ylj u ev rec).
{ apply(Yzo s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(PlaceT:YCH t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj z ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhIb;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhIm ev rec l a ->memory t a=memory s a).
{ intros a Small;transitivity(memory u a).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YYb 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YYb 1],u)=(r,t))in Push];exact(YhJ6 u t _ ev rec l r Mu Fr(proj1 Iu)Gap Bu PlaceT Push Flow a Small).
- unfold YhIm in Small;apply Scratch;[lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbI k _(Ybx k 8)(Yzh p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhIl bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp top Before After(proj1(proj1 Ix))Et _ _ Old(YhIn s t z ev rec l Fr Pz Slot(fun a W=>Post a(or_introl W))High)G).
- destruct Step as[Ptr Hb Al Span BG TG Du Bu0 W].
constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Hb|exact Al|exact Span|rewrite K by(cbn;tauto);exact BG|rewrite K by(cbn;tauto);exact TG|congruence|congruence|].
intros a A;rewrite Keep;[now apply W|change(w2n hp<=w2n top<=scratchStart)in Span;lia].
- intros k I;rewrite K;[now apply Saved|destruct I as[<-|I];[now left|right;apply in_or_app;now right]].
Qed.
End Qbx1.
