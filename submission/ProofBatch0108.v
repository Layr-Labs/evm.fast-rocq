From Candidate Require Import ProofBatch0085 ProofBatch0097 ProofBatch0096 ProofBatch0105 ProofBatch0100 ProofBatch0101 ProofBatch0000 ProofBatch0034 ProofBatch0062 ProofBatch0045 ProofBatch0039 ProofBatch0007 ProofBatch0002 ProofBatch0013 ProofBatch0055 ProofBatch0054 ProofBatch0086 ProofBatch0080 ProofBatch0060 ProofBatch0014 ProofBatch0001 ProofBatch0089 ProofBatch0066 ProofBatch0024 ProofBatch0025 ProofBatch0059 ProofBatch0003 ProofBatch0083 ProofBatch0006 ProofBatch0081 ProofBatch0084 ProofBatch0004 ProofBatch0032 ProofBatch0082 ProofBatch0040 ProofBatch0107 ProofBatch0090 ProofBatch0058 ProofBatch0047 ProofBatch0095 ProofBatch0038 ProofBatch0064 ProofBatch0023 ProofBatch0026 ProofBatch0041 ProofBatch0012 ProofBatch0011 ProofBatch0021 ProofBatch0067 ProofBatch0057 ProofBatch0093 ProofBatch0102 ProofBatch0106 ProofBatch0092 ProofBatch0071 ProofBatch0018 ProofBatch0022 ProofBatch0075 ProofBatch0077 ProofBatch0103 ProofBatch0043 ProofBatch0010 ProofBatch0061 ProofBatch0091 ProofBatch0098 ProofBatch0044 ProofBatch0036 ProofBatch0063 ProofBatch0009 ProofBatch0035 ProofBatch0078 ProofBatch0099 ProofBatch0056 ProofBatch0046 ProofBatch0070 ProofBatch0072 ProofBatch0094 ProofBatch0065 ProofBatch0037 ProofBatch0104 ProofBatch0076 ProofBatch0073 ProofBatch0019 ProofBatch0005 ProofBatch0088 ProofBatch0028 ProofBatch0074.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
Module Qbva.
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
Import QjI QgL QFG Qbr3 QdA QbZI QFl Qbi2 QT QU Qan Qgo QbM Qai QJ Qaj QY Qbi QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhDh input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")key ->Yct bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YsS s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YsS s u bs tx msg fence first).
refine(proj2(YNY input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj(proj1 I) (YwG s s bs tx msg fence first eq_refl))_ _ _ _ Call)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh4a bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (Yq2 s u w _ _ _ _ _ Read(YwG u w _ _ _ _ _ Frame))).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YJu u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post(Yq2 s u w _ _ _ _ _ Read(Yxh u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Yi1 s en bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yx _)Fr)(f_equal(@memaddrs 64 _)Fr)(f_equal(@be 64 _)Fr))as(_&Cache&Ix).
assert(Step:YsS en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+assert(Mode:Yem en bs tx key).
{ destruct Key as[Low|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Ygr en bs tx key Ix Mode)as(Tx&Bl).
exact(YgSp input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L).
+destruct(YlY en bs tx msg fence first key(Yci s en _ _ _ _ _ _(fun X V=>proj1(YwG s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
exact(Ygnp input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L). }
exact(conj(proj1(Step _ L)) (Yq2 s en last _ _ _ _ _ Read Step)).
Qed.
End Qbva.
Module Qbvb.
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
Import QjI Qjc QbYR Qbi7 QzY Qbi0 QbYI Qbva QbZV QFG Qbi8 QdA QbZU QbZZ QFl QbZa Qb3 Qh1 QT QU QqA Qaw Qan QaF Qaa Qah Qm2 Qgo QQ QbM Qa9 Qbz Qn9 Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YhDi input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,w2n rec<=w2n p ->scratchStart<=w2n p/\w2n rec<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUK q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YvQ boot o lower M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
pose proof Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaL _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e&r&_&R&_&Lo&_).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as<-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgQ0 input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Definition YhDj:=List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem YhDk input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f YhDj ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n rec<=w2n p ->memory z p=memory x p/\YsS x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YhDi input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT5 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[exact(Keep addr High)|].
exact(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl) (YgTD y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)).
- destruct(YVk h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpT y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
split.
2:{ exact(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl) (YgTC input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))). }
exact(YgT7 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Ygni input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(Yq2 x c z _ _ _ _ _(YwG x c _ _ _ _ _ eq_refl) (YhDh input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v D(reached_trans _ _ _ _ _ _ Visit Into)U P Tc eq_refl(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)Floor Call Bound)). }
exact(Ygny input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(Ygnx input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qbvb.
Module Qbvc.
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
Import QFl QUP QZ Qaa Qao QfC QEK QsY Qbz Qbd QgC QaS QeC Qma QN Qat QVr Qsf.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YhDl {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first(sp:word 64):nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->memaddrs z=memaddrs en -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) -> (forall low,YaK low(globals en) ->YaK low(globals z)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->YsS en z bs tx msg fence first ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz&Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YC b len a ->memory z a=memory en a)by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YC5 en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfi en ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfi en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YTf en ev rec tail Px)as(hp&Hp).
split.
- apply(YfYJ en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+exact Grow.
+intros a A;destruct(YzP en ev rec hp a(Yfi en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YK6 en ev rec hp a(Yfi en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YCc en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj Ob Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qbvc.
Module Qbvd.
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
Import Qjc QbvZ Qbvb QdA Qbvc QT Qan QaF QsY QQ Qa9 Qac Qai Qaq QJ Qab QN Qdf SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDm input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f YhDj ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(YhDk input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base&cap&sp&_&_&Sp&Le&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Hit)(Yaa _ _ _ _ At))as Mx.
destruct(YhDg x z f args body ls rt v sp Mx Name En Call Sp)as(Keys&Grow).
exact(YhDl x z o root stack ev rec tail l bs tx msg fence first rec(proj1 Bo)J(proj1(evaluate_invariants _ _ _ _ Call))Keys Grow(N.le_refl _) (fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qbvd.
Module Qbve.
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
Import Qjc QbvV QbvW QbvX QbvY Qbvd Qbvb Qb8R QdA QJD QDp Qro Qas QT Qky Qan QaF QaG QbE QsY QQ Qa9 Qac Qai Qaq QJ QaV Qab QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDn input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Ykq s bs tx msg fence first ev ->Yae s ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(YfyU base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhDb main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaP _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(YhDa input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(Yae(Yj h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhDc h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhDm input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbvb.YhDj map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhDZ s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qbve.
Module Qbvf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBO QbXE Qpa QqD QZ QT Qag QbBQ QbBP Qav Qck Qaa Qao QfC QaG Q29 QQ QB6 QwD Qac Qfj Qgi Qaf Qaq QJ QaS QN QbAV QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
Theorem YhDo input ctxt s0 k en t ev rec hp rv(P:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcF en ev rec -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(ev+n2w 88)%w ->Yjl en ev P -> (forall a,Yev en ev a ->P a \/scratchStart<=w2n a) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YcF t ev rec/\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfDt en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(Yop en t ev rec Pk(YBf en t Me(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbBQ.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDr Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbBQ.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbBQ.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:YN ProofBatch0082.QbBQ.log_site(strlit "log_append")ProofBatch0082.QbBQ.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfDs input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yjl x ev P).
{ pose proof Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yl;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Yfa,Yl;repeat split;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbBQ.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbBQ.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)by(intros p I;specialize(Range p I);lia).
destruct(Yf84(set_locals ls(dec_clock x))z ev entry h v P Mx Fr Ptr(proj2 Bound)Band P88 Px Name Log Ex)as(_&K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(Y1q input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p[->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:YcF x ev rec).
{ apply(Yop en x ev rec Pk(YBf en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(Yf8V(set_locals ls(dec_clock x))z ev rec entry h v Active Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
apply(Yop z t ev rec Pz(YBf z t(YI _ _ _ _ Ex Mx)(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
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
Import Base Classical.
Import QbXC Qbvf QUP QZ QT Qa2 QG3 Qe0 Qaa QfC QsY QbDV QbDT QQ Qbz QB6 QwD Qac QJ QaS QeC Qma QaQ QN QG QVr Qae Qsf Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YhDp input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s -> (forall hp owns,Y7 s bs tx msg fence first owns ->Yn s hp ->YfP4 s s ev hp bs tx msg owns tail) ->evaluate(Yh guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N((Sx&Px&Plx&L88) & (owns&Ren&Res) &Obs)Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor&_&_&_&Hc&Ac&Lim&_).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act&Tl&Asep).
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
change(w2n Yy)with scratchStart in Lim.
pose proof(YfP5 s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=YfP6 s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off&O& ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y7J s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:Yjl s ev P)by exact(YfP7 s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yy)in Lim.
assert(Owned:forall a,Yev s ev a ->P a \/scratchStart<=w2n a).
{ intros a[(tb&T&Del)|(ld&L&i&I& ->)].
- rewrite P136 in T;injection T as<-;left;left;exact Del.
- destruct Own as(ld' &data&n&cap&Slot&Vec&Low&Gap' &_).
rewrite L in Slot;injection Slot as<-;right;rewrite Yo by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(YhDo input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe(proj1(proj1 Sx))Hc Lim Act Band P88 Hbig Owned Run)as(Final&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name YfP1 ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key(preserves_key key 12)(Yh guestFn_emit_transfer_log))YfP1=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(YbN _ _(YbK name 12)_(Ok name I)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
destruct(YgMv s t _ cursor rv(or_introl eq_refl)M Hc Ac Lim Run)as(stop&Hst&Ast&Lo1&Hi1).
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
split;[split;[|split;[split;[|split]|split]]|].
- apply(YfP0 s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(Yop s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
destruct(YTf s ev rec tail Px)as(hps&Hps).
pose proof(Yfi s pp q(Tl pp q I))as(tq0&ok0&on0&oo0&oc0&sz0&st0&Q0&_&Oq0&_&Rq0&_).
pose proof Oq0 as(Q01&Q02&Q03&Q04&Q05).
pose proof Hps as Hq;unfold Yn in Hq,Hc;rewrite Hc in Hq;injection Hq as<-.
destruct(YzP s pp q cursor a(Yfi s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+destruct(YK6 s pp q cursor a(Yfi s pp q(Tl pp q I))Frq Hps A X)as(b&len&Rs&Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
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
- split.
+refine(YfOn s t cursor stop bs tx msg fence first((ev,rec)::tail)owns Ren Res(Yf8Z s ev rec tail Act Tl)Hc Hst Ast(conj Lo1 Hi1)_ _ Dom Be _ Kfive).
*apply Kg;cbn;tauto.
*apply Kg;cbn;tauto.
*intros a A;apply Keep;right;right;left;left;exact A.
+intros a H;rewrite<-(Obs a H);destruct H as([A|A] &_);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qbvg.
Module Qbvh.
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
Import QbY6 Qqq QFl QJD Qaa QsY QbDV Qbz QAt QeC QaQ QN Qae Qsf.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhDq {F}(s x:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yu2 s ev rec tail ->rj_inv s ev rec tail l bs tx msg fence first x ->Ykq s bs tx msg fence first ev ->YVH s ev tail ->YsS s x bs tx msg fence first ->YgPT s x ev ->forall hp owns,Y7 x bs tx msg fence first owns ->Yn x hp ->YfP4 x x ev hp bs tx msg owns tail.
Proof.
intros N(_&Tl&_) ((_&Px&_&L) &_&Obs)Res Apart Step(Pub&Words)hp owns Rt H.
assert(Rx:Ykq x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G&own&T&O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:YVH x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(Ymd _ _ _ _ _ N p r I)as(High&Fr).
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab&ok&on&oo&oc&size&stride&T&_& (O1&O2&O3&O4&O5) &_&B&_).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(YCc s x p tab base len T _ _ Seg).
- apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h&_&_&_&Top&_&Limit&_).
unfold Yn in Top;pose proof H as Hp;unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
destruct(YgD9 x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)as(d&n&c&_&_& (Data&_&Cap) &Pos&_&_&_&End&Clear).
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
End Qbvh.
Module Qbvi.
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
Import Qjc Qbve QbZ1 Qbl5 Qbvg Qbvh QbYJ Qb8R Qqq Qbi9 QdA QFl QJD QDp Qro Qh1 Qas QT Qky Qan QaF QbE Qah QsY QQ Qa9 Qac Qai QJ QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDr input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Ykq s bs tx msg fence first ev ->Yae s ev ->YVH s ev tail ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(YfyU base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhDn input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(YgtC input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Rel.
pose proof(Ygnz input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YG9 s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
exact(YhDp input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v D Map(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))N(Yj0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) (YhDq s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X)) (Yj0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(Yq2 s x y _ _ _ _ _ Rel(YwG x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End Qbvi.
Module Qbvj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qnd Qbvi Qbkj Qbra QblF Qqq QbWY QbWX QeQ Qbut QmI QzT Qbfu Qui Qbre QbOY QDp QbWT QcI Qas QT Qaw QYJ Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qah Qcm Qzy QaE Qos Qbq QaR QQ QaH Qb6 Qac Qai Qaz QlQ QJ QY QN QG Qap Qay Qd3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhDs input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo -> ~YhCa(dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->FLOOKUP(globals x)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 255)) ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yac guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Ykn _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yog bs tx msg fence first x en eq_refl Targets)as Ready.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
pose proof Je as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:Yck en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))).
assert(Apart:YVH en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(YhDr input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P(path_mapped _ _ _ _ M Sys)Here Fetch B Loc Order ltac:(lia)TimeSys Len Orders Marks(proj1(proj1 Good)ev E)Buf Apart u Call)as(Post&PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(Yh5P cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path FromHead TimeSys _ ltac:(lia)Fetch Call After Before Je Orders Ready Good Len L0 PL O BA Low SP Nib FP FB Ge(ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(YgtN en bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia)Before After Orders Marks Good Len B Loc Order Fetch Call)as Advance.
destruct(Y9Z en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)as(ws&item&initial&Placed& (Gap0&Safe) &Live0&Prefix).
destruct(YfzU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)as(kept&Common&Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed(conj _(fun parent A q I=>Safe parent A q(proj1(Sub q I))))Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qbvj.
Module Qbvk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qnd QeQ QmI Qjl Qbfu Qbk5 Qbrc Qbre Qbrd QbT6 QDp QbWT QcI Qas QZ QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaG QbE Qah Qcm Qzy QaE Qbq QaR QQ QaH Qb6 Qac Qai Qaz QlQ QJ Qab QY QN QG Qap QdJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhDt input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrc head edge ->Yb8 x tx ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 71)) ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5V input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yog bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm&target&Msg&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:Yb8 en tx).
{ apply(Yih x en tx Fields);intros;reflexivity. }
split.
{ refine(YgDz main sys en u root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)Here Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(Ygq en en h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eq(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))))as(_& (X&R0&_) & (_&Lh) &Ih).
assert(Bh:Yae h ev)by(change(Yae(Yj h)ev);rewrite Eq;exact Buf).
assert(Fh:Yb8 h tx).
{ apply(Yih en h tx Fen);intros spec I;unfold Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory en). }
destruct(proj1(Yog bs tx msg fence first en h Eq Ren)ev(proj1(proj1(proj1 X))))as(ch&tgt&PtrH&TgtH&Kh&Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(Yh5R input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ch tgt D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh)))))Run Good)as(By&Jy&_).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head Yz en).
{ refine(Ykn _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(Yh5S input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0)). }
right;intros items Rows.
destruct(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as(ws&item&_&Work&_&_&_&Prefix&_).
exact(proj2(YgrD input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items ws item kb D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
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
Import Qnd QbWX QeQ Qep Qbut QmI Qbuv Qbfu Qbvk QDp QcI QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaE Qbq QaR QaH Qb6 Qbd Qai Qaz Qb5 QJ QN Qgp QG Qap QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDu(codes:list N) (s t:S)j:Prop:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\~Yss s b/\ (List.In(w2n b)codes \/160<=w2n b<=164/\YhCa s)).
Definition YhDv(codes:list N):Prop:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut ->Yln x ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YhDu codes(dec_clock x)y j ->Head y/\YbZ start y.
Theorem YhDw input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Yb8 x tx/\Ye2 bs tx msg fence first x/\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhDv YhCj ->YhCd start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Rest] &_)]|(NC&pc&b&Pc&Fetch&NE&NS&Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&Targets&kb&Layout).
unfold w2w in Fetch;rewrite<-Byte in Fetch.
rewrite Eq in*.
exact(YhDt input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qbvl.
Module Qbvm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qbvj QbvS QbWX QeQ Qep Qbut QmI QzT Qbfu QDp QbvR Qbvl QcI QT QYJ Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaE Qbq QaR QaH Qb6 Qbd Qai Qaz Qb5 QJ QN Qgp QG Qap Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDx(codes:list N) (s t:S)j:Prop:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\~Yss s b/\ (List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\YhCa s)).
Definition YhDy(codes:list N):Prop:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut ->Yln x ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YhDx codes(dec_clock x)y j ->Head y/\YbZ start y.
End Boundary.
Theorem YhDz start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Ye2 bs tx msg fence first x/\YfY x bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhDy start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDT ->YhDv start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDQ.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhDU _ Byte No))))))]. }
destruct(classic(YhCa(dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhDs input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qbvm.
Module Qbvn.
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
Import QcD QbWV QbOH QeC Qau.
Open Scope N_scope.
Import ListNotations.
Import Qbm7 Qbbi QbN Qma.
Lemma YhE0(p r top:word 64)tail:List.In(p,r)tail ->exists child,List.In(child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u)rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as<- <-;exists top;now left.
- destruct(IH u I)as(child&J);exists child;now right.
Qed.
  Lemma YhE1(s:state 64 HostMemory.HostMemory)ev rec tail bs pl tx msg fence first ws item:YaH s ev rec tail ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yaz s ws item ->Ylc pl bs msg item -> ~YgLN s ev msg ->Yx0 s msg ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yav(YeO s p)item.
Proof.
intros C(owned& (_&_&_&_&_&_&_&BT&TF&FM&_) &Own)Cache Loc Active Clear p r I.
assert(No:~YgLN s p msg).
{ destruct I as[E|J].
- injection E as<- <-;exact Active.
- destruct(YhE0 p r rec tail J)as(child&Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_&End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End Qbvn.
Module Qbvo.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QZ QDV Qbu Qgz Qhw Qc5 FrameIterationWork Qa4 Qbq QaR Qbz QAt Qab Qa3 Qsf.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition saved_mark(s:S)r:Prop:=Yl s r 16=panSem.Word(n2w 0) \/w2n(Y8(memory s)r 48)<=w2n(Y8(memory s)r 8).
Definition saved_marks(s:S)(fs:list(word 64*word 64)):Prop:=forall p r,List.In(p,r)fs ->saved_mark s r.
Lemma YhE2 root stack fs:nested_frames root stack fs ->forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r[Eq|I].
- injection Eq as<- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as<- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.
Lemma YhE3(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yei s t ev rec ->saved_marks s((ev,rec)::tail) ->saved_marks t((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(YaL _ _ _ N)as((_&Gap&_) &_).
assert(Band:YcMs ev rec r).
{ destruct I as[Eq|I];[injection Eq as<- <-;now left|].
right;split;[exact(proj1(Ymd _ _ _ _ _ N p r I))|].
exact(YhE2 _ _ _ N p r(or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(Y7l ev rec r i Gap Band B D)). }
unfold saved_mark,Yl,Y8;rewrite !K by lia;exact(Old p r I).
Qed.
Lemma YhE4(s:S)r parent prev kind m:saved_mark s r ->Yjk s r parent prev kind m ->kind<>n2w 0 ->w2n(Y8(memory s)r 48)<=w2n prev.
Proof.
intros[Bad|Bound] (_&V&K&_)NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(Y8(memory s)r 48)<=w2n(theWord(Yl s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End Qbvo.
Module Qbvp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbvn Qbut Qbfu QbkK Qbbi QmN QbN QeC QN Qae Qbvo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Fixpoint packets_ordered(s:S)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>packets_ordered s tail/\ forall b len,YcH s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcH s p a n ->w2n a+n<=w2n b end.
Definition Ysx(s:S):Prop:=forall ev rec tail,YaH s ev rec tail ->packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail).
Lemma YhE5 s:Ysx s ->~YhCa s.
Proof.
intros O(ev&rec&tail&Chain&l&data&cap&p&r&b&len&Slot&D&C&Small&Low&I&Rel&Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain))data(8*cap)_ p r I b len(or_introl Rel)).
right;exists l,cap;auto 6.
Qed.
Lemma YhE6 s t frames:packets_ordered s frames -> (forall p r,List.In(p,r)frames ->forall b len,YcH t p b len ->YcH s p b len) ->packets_ordered t frames.
Proof.
induction frames as[|[ev rec]tail IH];[auto|].
intros(Old&Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r(or_intror I))].
- intros b len A p r I a n B.
exact(Before b len(Back ev rec(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Definition YhE7(s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=forall p r,List.In(p,r)tail ->forall a n,YcH s p a n ->w2n a+n<=w2n hp.
Lemma YhE8 s ev rec tail bs tx msg fence first hp:YaH s ev rec tail ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->YhE7 s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(YhE0 p prev rec tail I)as(ch&J).
assert(Edge:Yyu s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(Ygrf s bs tx msg fence first p prev[]Single LogP)as RX.
destruct RX as(h&_&_&_&Top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
unfold Yn in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
exact(proj2(proj2(Bound a n Item))).
Qed.
Lemma YhE9 s t ev rec tail hp:packets_ordered s((ev,rec)::tail) ->YhE7 s tail hp -> (forall p r,List.In(p,r)tail ->forall b len,YcH t p b len ->YcH s p b len) -> (forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b) ->packets_ordered t((ev,rec)::tail).
Proof.
intros(Older&Before)Below Back Advance;split;[exact(YhE6 s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _(Below p r I a n Back)New)].
Qed.
End Qbvp.
Module Qbvq.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QnC Qbvp QbRt Qgz Qhw QmN Qc5 Qaa FrameIterationWork Qa4 QbN QaG Qbq QaR QfF Qbz Qb6 QhM QAt Qab QgI Qa3 Qio Qsf.
Import Qbvo.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEA(s t:S)ev rec tail root stack child fresh kind msg:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yu2 s ev rec tail ->Ysx s ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->saved_mark t fresh ->kind<>n2w 0 ->Yjk t fresh ev rec kind msg ->Yei s t ev rec -> (forall b len,YcH t ev b len ->YcH s ev b len) -> (forall b len,~YcH t child b len) ->Ysx t.
Proof.
intros C N(_&Full&_)Old Et Ct Mark NZ Link Obs Parent Empty e top rest(E&R&Chain).
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
2:{ intros p r[Pair|I].
- injection Pair as<- <-;exact Mark.
- exact(YhE3 s t ev rec tail root stack N Obs(proj2(Old ev rec tail C))p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(YhE6 s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
- injection Pair as<- <-;exact Parent.
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y4h s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhEB head n:YAo 1 head=Some n ->Ysx(Yc9 head).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(YdYB head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymx _ e r _ Ch _(spill_root(Yc9 head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q[Pair|I];[injection Pair as<- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev[]].
Qed.
Definition YhEC head(cut:N) (Valid:S->Prop):Prop:=forall a b,Qbq.driver_prefix head a ->Yan Yar a=true ->evaluate(YR,dec_clock a)=(None,b) ->Yan Yar b=true ->cut<clock b ->Valid a ->Valid b ->Ysx a ->Ysx b.
Lemma YhED head cut(Valid:S->Prop)n:YAo 1 head=Some n -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Valid x) ->YhEC head cut Valid ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->Ysx x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(YhEB head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After(Prior a P On ltac:(lia)) (Prior b(Qbq.prefix_next head a b P On Iter)Next After)(IH On ltac:(lia))).
Qed.
Lemma YhEE(s t:S):Yj t=Yj s ->Ysx s ->Ysx t.
Proof.
intros Frame Old ev rec tail(E&R&Ch).
assert(C:YaH s ev rec tail).
{ rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
exact(conj E(conj R(YhF t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch))). }
split.
2:{ unfold saved_marks,saved_mark,QZ.Yl;rewrite(f_equal(@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(YhE6 s t _(proj1(Old ev rec tail C))).
intros p r I b len.
change(YcH(Yj t)p b len ->YcH(Yj s)p b len).
now rewrite Frame.
Qed.
End Qbvq.
Module Qbvr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnC Qvy Qbvp QbRt Qbfu Qgz Qhw QmN Qaa QfC QbN QaG Qbz Qbd QAt Qcn QeC QN Qa3 Qio Qae Qsf Qbvo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YhEF(s t:S)ev rec tail root stack hp:spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->(packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)) ->YhE7 s tail hp ->Ya7 t ev rec ->Yei s t ev rec -> (forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b) ->Ysx t.
Proof.
intros C N Full Old Below(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _ C(proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
split;[|exact(YhE3 s t ev rec tail root stack N Obs(proj2 Old))].
refine(YhE9 s t ev rec tail hp(proj1 Old)Below _ Advance).
intros p r I.
destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y4h s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhEG(s t:S)ev rec tail root stack bs tx msg fence first hp:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yu2 s ev rec tail ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->Ya7 t ev rec ->Yei s t ev rec -> (forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b) ->Ysx t.
Proof.
intros C N(_&Full&_)Old Read Chain H.
exact(YhEF s t ev rec tail root stack hp(proj2(proj2 C))N Full(Old ev rec tail C) (YhE8 s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.
Lemma ordered_pop(s t:S)child top ev rec tail root stack bs tx msg fence first hp:YaH s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yu2 s child top((ev,rec)::tail) ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((child,top)::(ev,rec)::tail) ->Yn s hp ->Ya7 t ev rec ->Yei s t ev rec -> (forall b len,YcH t ev b len ->YcH s ev b len \/w2n hp<=w2n b) ->Ysx t.
Proof.
intros C Nested(_&Full&_)Old Read Chain H.
pose proof(YhE8 s child top((ev,rec)::tail)bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top((ev,rec)::tail)C)as((PrevOrd&_) &Marks).
assert(Order:packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r(or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
refine(YhEF s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r(or_intror I)).
- intros p r I;exact(Bound p r(or_intror I)).
Qed.
End Qbvr.
Module Qbvs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbas QbWY QbWX QbiO QN4 Qbvq Qbvr Qbvp QmI QbSS Qbat Qbau Qbfu Q94 QUP QZ Ql9 Qe0 QdU QaF Qaa Qcp FrameIterationWork QbT QfC QbN QaG Qcm QaE Qbq QQ Qbz Qbd QwD Qac QhM Qaz Qb5 QbD5 Qo9 QsB QeC Qma QN Q8V Qgp Qap.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhEH(s t:state 64 F)ev rec tail root stack l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yq0(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->Good s ->YaH s ev rec tail ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ysx s ->Ysx t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(YeO s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(_&Del).
destruct(Ye1v s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
refine(YhEG s t ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Read Res H(proj1 End)Obs _).
intros b len Item;left;destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma YhEI(en out:state 64 F)root stack ev rec tail l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (YsF en op \/Yss en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(Yz,en)=(None,out) ->Good en ->YaH en ev rec tail ->Ye2 bs tx msg fence first en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Ysx en ->Ysx out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
change(w2n hp<=scratchStart)in Hi.
destruct(YfeT en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yeqy en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yeqr en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgAy ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdO en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeR en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2L en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yev en ev a ->memory out a=memory en a).
{ intros a A;destruct(YzP en ev rec hp a(Yfi en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLj ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhEG en out ev rec tail root stack bs tx msg fence first hp Chain N Ps Old Read Res Hp(proj1 Wo)Obs _).
intros b len A;left;exact(YgV6 en out ev rec Act Own b len A).
Qed.
Lemma YhEJ(start head x y:state 64 F)j:mapped head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbq.driver_prefix head x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->Ye2 bs tx msg fence first x ->Good x ->evaluate(YR,dec_clock x)=(None,y) ->source_work YE YR(dec_clock x)=Some j ->Ysx x ->~Ysx y ->QbiO.log_pending(dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &R) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Ycl head x P)).
destruct(YlZ _ _ _(proj1 Mx)Run W)as[Finish|(pc&u&b&w&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybj(YaX(dec_clock x))pc)in*.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(Yog bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(YhEE x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(Yq0(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(YhEE u y End).
exact(YhEH(Ybj(YaX(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(YhF(dec_clock x)en _ _ _ eq_refl Spill)))Ren(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
destruct(classic(YbH(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(YsF en b \/Yss en b)).
{ intro Short;apply Bad;apply(YhEE u y End).
exact(YhEI en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(YhF(dec_clock x)en _ _ _ eq_refl Spill)))Ren(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
change(~YsF en b/\~Yss en b);tauto.
Qed.
End Bank.
End Qbvs.
Module Qbvt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvm QbWX QbiO Qbvs Qbvq Qbvp QmI Qbfu QaF Qcp FrameIterationWork Qa4 QbT Qam Qbq QaR Qbd Qb5 QN Qgp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhEK(codes:list N) (s t:S)j:Prop:=YbH s t j \/ (~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ~YsF s b/\~Yss s b/\ List.In(w2n b)codes).
End Boundary.
End Qbvt.
Module Qbvu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjc QblN QbsF QblO QblH QblQ QblT QblL Qb8R QbWY QbWX Qbvq Qbvr QbRv Qbvp QmI Qbfu Qbiq Qbin Qbbn QDp QbWT Qro QcI Qas QT Qe0 Qan QaF FrameIterationWork QbT QaG Qah Qzy QaE Qos QsY QQ Qbd Qac Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhEL input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysd msg tx s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfk bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ysx s ->Ysx t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Old.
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
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(B:Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(Yh6q input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Et&Ct&_) &_&Obs).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YhEG s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Stt Obs _).
enough(H:YgtP s t bs tx msg fence first ev hp).
{ destruct H as(Del&Vector).
intros base len[D0|(q&c0&S0&Data&Size&Small&Heap&Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet&_).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(YgtZ s ev l hp bs tx msg fence first t Slot _).
refine(Ygti s ev rec l hp bs tx msg fence first main sys t lower Ms(proj1 Live)Site Fetch Fr Gap(YcS s ev rec Live)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(YfyU start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++ [strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygtf input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(Ygtd input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time Init Journal Hit Eq At Here En Run Bound Hp).
- exact(Ygtc input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem YhEM input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ye2 bs tx msg fence first s ->Ysd msg tx s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>saved_log_left s op) ->Yr6 s t j(fun _ op=>YgpN s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(YhEE u t End).
refine(YhEL input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8B msg tx s en eq_refl Orders) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yog bs tx msg fence first s en eq_refl Ready) (YhEE x en eq_refl Edge)).
Qed.
End Qbvu.
Module Qbvv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzq Qbax QbYk QbiM Qbvr Qbvp Qgw Qbfu QOA Ql9 QdU QaF QbN QVj Qxf QQ Qbz Qbd QwD QAt QJ QeC QN QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEN(s t:S)ev rec tail root stack bs tx msg fence first hp:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yu2 s ev rec tail ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->YdO s t ev rec -> (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->Ysx t.
Proof.
intros C N Pack Old Read Res H(Exec&Obs)Cells.
refine(YhEG s t ev rec tail root stack bs tx msg fence first hp C N Pack Old Read Res H(proj1 Exec)Obs _).
destruct(YaL _ _ _ N)as((Fr&_) &_).
intros b len A;left;exact(YgRH s t ev rec Fr(proj1 Pack)Cells b len A).
Qed.
Lemma YhEO input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s -> (w2n op=53 \/w2n op=86 \/w2n op=87) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysx t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch;assert(Test:w2n op=53 \/exists c,w2n op=YGL c)by(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);destruct Test as[Code|(c&Code)];rewrite Code in Fetch.
- exact(YfKn input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- exact(YfJo c s t ev rec Fetch M Fr Gap(proj1 X)Call).
- intros a A _;exact(YgoU input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(YgoT c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.
Lemma YhEP input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Yk4 op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysx t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
- exact(YU9 input ctxt s0 k s t ev rec _ D Site(proj2(YgVD op Cases))Fetch M Fr Gap(proj1 X)Call).
- intros a A _;destruct(YgVD op Cases)as(Check&Price).
exact(YgVE input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End Qbvv.
Module Qbvw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbb6 Qbdb Q3x Qbad QbiW Qep Qbvv Qbvq QbRv Qbvp QmI QbYa Qbfu Qbie Qbbn QcI Qas QUP QT Qan QaF Qaa FrameIterationWork QbT QfC QaG Qzy QaE Qos QsY Qbd Qai QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhEQ input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in((op=49 \/op=63 \/op=59) \/ (op=60/\Yer s)) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ye2 bs tx msg fence first s ->Ysx s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Ysx t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Read Old Fetch Call.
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
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read C Hp _ _).
- destruct Kind as[Kind|(-> &Copy)].
+destruct(YgcA input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
+destruct(YgE2 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
- intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
destruct Kind as[Kind|(-> &Copy)].
{ exact(YgVT input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YgUi input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)).
Qed.
Theorem YhER input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ye2 bs tx msg fence first x ->Yln x ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ b=>Ygoq s b) ->Yr6 s t j(fun _ b=>Ygp6 s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:intro Kind;apply Bad;apply(YhEE u t End);refine(YhEQ input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo D _ Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start x en eq_refl(N.le_sub_l _ _)Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live) (Yog _ _ _ _ _ x en eq_refl Read) (YhEE x en eq_refl Old)Fetch Call).
- now left.
- right;exact(conj Kind(proj1(YrF x en Fuel eq_refl))).
Qed.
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
Import Qlz QLN QCi Qbbr Qbvv Qbvq QbRv Qbvp QmI QbYa Qbfu QbgU Qbii Qbh2 Qbbn Qbig QbbD Qbh5 QDp QbWT QcI Qas QUP QT QdZ Ql9 Qan QaF Qaa FrameIterationWork QbT QfC QaG Qzy QaE Qos Qfs QsY Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhES(x t:S)j(R:S->word 8->Prop)(test:N->Prop):let s:=dec_clock x in Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>R s op) -> (forall en u op,Yj en=Yj s ->clock en<=clock s ->reached YR s Yz en ->R s op ->test(w2n op) ->eval en Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->Ysx en ->Ysx u) ->Yr6 s t j(fun en op=>R s op/\~test(w2n op)).
Proof.
intros s Old Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YhEE u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(YhEE x en eq_refl Old)).
Qed.
Theorem YhET input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ysx s ->Ysx t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved Old.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUN ev rec a \/YeR ev rec a) ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->YfW s t tx msg/\YdO s t ev rec/\Yfm s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgVe input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(YglZ input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygld input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkM s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_&Bank&_).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Bank _).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x(or_intror(conj Cls(conj Unt(conj Rx Skip))))Hand Cell)))).
Qed.
Theorem YhEU input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ye2 bs tx msg fence first x ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>Ygp9 s op) ->Yr6 s t j(fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(YhES x t j Ygp9(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhET input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yog bs tx msg fence first x en Eq Read)Old).
change(Yb8(Yj en)tx);rewrite Eq;exact Fields.
Qed.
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
Import BBCopy QbSo QbWY QbdM QbdN QbWX Qep Qbvx Qbvr QbRv Qbvp QmI Qbfu Qbin Qbbn Qbim QcI Qem Qcl FrameIterationWork QaG QbE QaE QQ Qbz Qbd Qac QJ Qab QY QN QG Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhEV(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->YZ x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->Ye2 bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>YgpH s op) ->Yr6 s t j(fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(YhES x t j YgpH(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:YZ en)by(change(YZ(Yj en));rewrite Eq;exact Ax).
pose proof(proj1(YrF x en Fuel Eq))as Copy.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Yt9 start x en Eq Le Bank)as Bn.
destruct(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &Res) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yae en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvx en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybt en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdK en ev)as Al.
destruct(YgCs start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
destruct Rt as(hp&_&_&_&H&_&Max&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(Ygbg start en u root stack ev rec tail l(w2n op)_ _ bs tx msg fence first hp C H Max(proj1(proj1 Head)ev Ev)M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(YhEG en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old(Yog _ _ _ _ _ x en Eq Read)C H(proj1 St)Obs(Ygbj en u ev rec l hp(proj2(proj2(proj2 X)))Origin)).
Qed.
End Qbvy.
Module Qbvz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q0J Qzq QbiT Qbb0 QbiV Qbvv Qbvp Qbfu Ql9 QdU QaF QbN QQ Qbz Qbd QJ QeC QN QG Qae QU3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEW input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s -> (w2n op=64 \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysx t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(YU9 input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap(proj1 X)Call).
- exact(YfSV input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- intros a A _.
exact(Ygoi input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N X Res Call a A).
- intros a A _.
exact(Ygoj input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.
Lemma YhEX(s t:S)ev rec tail root stack bs tx msg fence first hp l op:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysx s ->Ye2 bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n hp<=scratchStart ->YdO s t ev rec ->Ygom s t ev rec op ->Ysx t.
Proof.
intros C N X Old Read Res H Max Bank(_&_&_&Low&Cells).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H Bank _).
intros a A _;exact(YgVL s t root stack ev rec tail l hp N X H Cells(fun x _ B=>Low x ltac:(lia))a A).
Qed.
End Qbvz.
Module Qbw0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbiR QbiU QbiV QbWX QbiO Qbvv Qbvq Qbvz Qbvp QmI Qbfu Qbbn QcI Qe0 QdU FrameIterationWork QbT QbN QaG QQ QWg Qbz Qbd QhK Qgk QhM Qaz Qo9 QlQ QJ QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhEY input ctxt s0 k(x y:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->YZ x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,dec_clock x)=(None,y) ->source_work YE YR(dec_clock x)=Some j ->Ysx x ->~Ysx y ->QbiO.log_pending(dec_clock x)y j ->Yr6(dec_clock x)y j(fun _ b=>Ygoo(dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad[Clean|(NC&pc&b&Pc&Fetch&Other)].
{ now left. }
pose proof(Ykn _ _(dec_clock x)y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlZ(dec_clock x)y j(proj1 M)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _(conj Call(conj End _))))).
{ exact(Ykn _ _(dec_clock x)y j pc(proj1 M)(reached_root _ _)Step W NC Pc). }
assert(Fail:~Ysx u)by(intro Yes;exact(Bad(YhEE u y End Yes))).
pose proof(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(Yog bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhEE x en eq_refl Old)as Oe.
assert(C:YaH en ev rec tail)by exact(conj Ev(conj Cur(YhF(dec_clock x)en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs)ev Ev)as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&Hp&_&Max&_) &_) &_).
assert(LoadOk:Ygod(dec_clock x)b).
{ destruct Other as(I&E&Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(YhEO input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:Ygof(dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(YhEP input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:Ygok(dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(YhEW input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;change(YF x ev)in Ev;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(YcS en ev rec(proj1 Xe))as Low.
refine(YhEX en u ev rec tail root stack bs tx msg fence first hp l(w2w b)C Nest Xe Oe Re Res Hp Max _(Ygop input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap(proj1 Xe)Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=YMP rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(YfLc en u ev rec Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
- exact(YfNZ input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
Qed.
End Qbw0.
Module Qbw1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb0 QbiW Qbb1 QbWX QbiO Qgx Qep Qbw0 Qbvv Qbvq Qbvp QmI Qbfu Qbgo Qbbn QcI Qaw Qe0 QdU Qan QaF FrameIterationWork QbT QfC QbN QaG Qah QmA QQ Qbz Qbd QhM Qaz Qo9 QJ Qma QY QN Qat QG Qap Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhEZ input ctxt s0 k(x t:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yln x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->YZ x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,dec_clock x)=(None,t) ->source_work YE YR(dec_clock x)=Some j ->Ysx x ->~Ysx t ->QbiO.log_pending(dec_clock x)t j ->Yr6(dec_clock x)t j(fun _ b=>Ygoq(dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(YhEY input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Pre&_).
destruct Mid as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ynd en(w2n op)))as[Test|No].
2:{ destruct(YgE6 en(w2n op)No(Ygor _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(YrF x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(Ygk x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(YiH x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(Yog bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhEE x en eq_refl Old)as Oe.
assert(C:YaH en ev rec tail)by exact(conj Ev(conj Cur(YhF x en _ _ _ eq_refl Spill))).
destruct Bank as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&_) &_).
pose proof(YUk start en M(Yac guestAst _ s0 D)Hit)as KR.
destruct(YgE3 input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)as(_&Keys&Keep).
destruct(Ygl7 input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
destruct(YgVN input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_&Cells).
apply Lost;apply(YhEE u t End).
refine(YhEN en u ev rec tail root stack bs tx msg fence first hp C Nest(proj1(proj2 Xen))Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(YgVL en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(YK6 en ev rec hp a(Yfi en ev rec Full)Fr Ptr A Fit)as(base&len&R&Cw).
destruct Cen as(owns&_&Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YC in Cw;apply Keep;lia.
Qed.
End Qbw1.
Module Qbw2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qep QzC Qbvv Qbvx QbRv Qbvp QmI QbYa Qbfu Qbii Qbbn Qbik QoP QbaR QbaS QDp QbWT QcI Qas QT QYJ Qcl FrameIterationWork QaG QaE Qos QQ Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhEa input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>saved_self_left s op) ->Yr6 s t j(fun _ op=>YgpE s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(YhES x t j saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep)as(((H&Xs) &Chain) &_).
destruct(YpP bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(YrF x en Fuel Eq))as Copy.
pose proof(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Here.
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt en ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(YhEN en u ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old(Yog _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(YgEF input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call))_).
intros z Own High.
destruct(YFC en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgUS input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qbw2.
Module Qbw3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql7 Qag QU Qav Qck QaF QmR Qd2 Qp4 Qaqs Qaz QN Qo6 Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhEb {F}(s t:state 64 F):code s=Yi ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ybq8(globals s) ->Ybq8(globals t).
Proof.
intros C Fetch Run Order.
destruct(YaB YE Yz s)as(k&W).
set(en:=YaY s(n2w 85)).
assert(Op:Ya en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>YdyL en z(n2w 85)r C Op eq_refl Order)as Cursor.
destruct(Yg2 s t _ k C Fetch Run W)as(z&j&J& [(rv&Body& -> &_)|(exn&h&Body&Error&_)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec&Cur&Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
assert(Cz:code caught=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site YEi neutral YwR=true/\check_live false YwR=true/\Yq8 YwR)by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex&Live&Safe).
exists rec;split.
+rewrite(Yap _ _(proj2 active_writer_table)(YwR,caught)Cz eq_refl _ _ Error);exact Cur.
+exact(Y1a YwR caught t(w2n rec)None Cz Ex Live Safe Ord Error I).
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
Import QbZd Qbw3 QZ QdZ Qgz QaF Qaa Q5T Qao QaG QbE Qfs Qbd Qp4 Qcn Qbu QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YhEc {F}(s t:state 64 F)ev rec:=forall a,YMf ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->Ye9 ev rec a ->memory t a=memory s a.
Theorem YhEd {F}(s t:state 64 F)ev rec l:code s=Yi ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->Yae s ev ->Ya7 t ev rec ->YhEc s t ev rec -> (forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Yg4j(w2n fp)(globals t)) ->Yei s t ev rec/\placeP t ev rec l/\Yae t ev.
Proof.
intros C Fetch Run Fr Gap((St&Bank&Record) &Pl&Log)Buf Stack Watch Mono.
pose proof St as(E&R&_&b&sp&cap&fp&top&B&_&K&_&_&_&_&T&Fp&_&Ord&_).
destruct Bank as(base&size&ptr&B0&K0&T0&Top&Apart).
rewrite T in T0;injection T0 as<-;rewrite B in B0;injection B0 as<-;rewrite K in K0;injection K0 as<-.
assert(Order:Ybq8(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(YhEb s t C Fetch Run Order)as(r&Cr&f&p&Fp' &Ptr&_&Limit).
pose proof Stack as(Et&Rt&_);rewrite Rt in Cr;injection Cr as<-.
destruct Record as(e&r&A&Cur&_&Low&_&Saved).
unfold YF in E,A;rewrite E in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yei s t ev rec).
{ intros a(H&D).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i&I& ->)|Large];[rewrite Yo by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;rewrite Yo in Band by lia;lia. }
assert(Keep:forall i,List.In i[8;24;32;40;88;232] ->Yl t ev i=Yl s ev i).
{ intros i I;cbn[List.In]in I;unfold Yl.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yo;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]];intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Yo in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+split;[exact Stack|split].
*exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
*exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]. }
unfold Yl,Y8 in*;rewrite !Link by lia;exact Saved.
+split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w&Fw&Rest);destruct(Mono w Fw)as(w' &Fw' &Le).
exists w';split;[exact Fw'|].
unfold Yl in Keep;unfold Y8 in*;rewrite !Keep by(cbn;auto 8);lia.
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
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qbw4 QUP Qaa Qao Qbd QwD QgC QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Lemma store_scratch {F}(s t:state 64 F)ev rec hp:YC5 s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->YhEc s t ev rec ->forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;lia).
assert(Band:w2n rec+104<=w2n x/\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(YzP s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qbw5.
Module Qbw6.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbkJ Qbhl Qbkd QbaN QzC QzT QbhI Qbfu QbZd QDp Qbw4 Qbw5 Qro Qas QT QYJ Qgz QdU Qan QzJ Qcl QaF Qaa Q5T QfC QaG QbE QaE Qos Qfs QQ Qbz QwD Qai Qcn Qaf Qaq QJ QaV Qeh QeC QY QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEe input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yae s ev ->Yei s t ev rec/\placeP t ev rec l/\Yae t ev/\ (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YMf ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t/\Ya7 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(YgsF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
- destruct(Ygrd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt&Stack).
assert(Watch:YhEc s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(YgUO input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(YgnM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Yg4j(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(YaP _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(Yg4q s t(w2n fp)lower None Code _ Call Logic.I ltac:(lia)_).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4i start x p lower M Base U P Al(QY.reached_trans _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(YhEd s t ev rec l Code Fetch Call Fr Gap(conj(proj1 X)(proj2(proj2 X)))Buf Stack Watch Mono)as(Obs&Place&Buffer).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp(Yfi s ev rec(proj1(proj1(proj2 X))))Fr Gap Hp Limit Watch).
Qed.
End Qbw6.
Module Qbw7.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYk Qep Qbvx Qbvr QbRv Qbvp QmI QzT Qbfu Qui Qbbn Qbik Qbim QDp QbWT Qbw6 QcI Qas QT QYJ Qan QzJ FrameIterationWork QaG QaE Qos QQ Qai QJ QY QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEf input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>YgpE s op) ->Yr6 s t j(fun _ op=>YgpH s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(YhES x t j YgpE(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
pose proof(YpP bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(Yog bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix& (child&rr&a&b&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
pose proof St as(E' &_);pose proof(proj1 Se)as Ee.
unfold YF in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as<-;injection Ee as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
destruct(YhEe input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time N X(C ev rec tail Chain) (proj1(YrF x en Fuel Eq))J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)Key(proj1(proj2 Target)) (proj2(proj2(proj1 Ix)))Older Above Stop Target(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)Buf)as(Obs&Place&Buffer&Hot).
refine(YhEG en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Target(C ev rec tail Chain)Hp(proj1(proj1 Place))Obs _).
intros base len A;left;exact(YgRH en u ev rec Fr(proj1(proj1(proj2 X)))Hot base len A).
Qed.
End Qbw7.
Module Qbw8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz Qep QzC Qbvv Qbvx QbRv Qbvp QmI QbYa Qbfu QbgU Qbie Qbdg Qbbn Qbig Qbh0 QDp QbWT QbmA QcI Qas QUP QZ QT Qaw QYJ Ql9 Qcl QaF Qaa FrameIterationWork QfC QaG Qah QaE Qos QQ Qbd Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhEg input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ysx s ->Ysx t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUN ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YglW input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
refine(YhEN s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read(Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(Watch 72(or_introl eq_refl)))_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(YgvN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell))).
Qed.
Theorem YhEh input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yln x ->Ye2 bs tx msg fence first x ->Ysx x ->~Ysx t ->Yr6 s t j(fun _ op=>Ygp6 s op) ->Yr6 s t j(fun _ op=>Ygp9 s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(YhES x t j Ygp6(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhEg input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(YrF x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yog _ _ _ _ _ x en Eq Read)Old).
- change(Yb8(Yj en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qbw8.
Module Qbw9.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbWX QbiO Qep Qbvw Qbvy Qbw1 Qbvx Qbw2 Qbw7 Qbw8 Qbvp QmI QzT Qbfu Qbin Qbbn QDp QcI Qas QT QYJ Qan QzJ FrameIterationWork QaE Qos QQ Qac Qai Qaz QJ QY QN QG Qap Qay Qd3 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEi input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysx x ->~Ysx t ->YZ x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->QbiO.log_pending s t j ->Yr6 s t j(fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(YhEV start x t bs pl rows n bo arr tx log buf address msg fence first lo j M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(YhEf input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(YhEa input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(YhEU input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time ltac:(lia)Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(YhEh input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(YhER input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j D Sys At U P Time ltac:(lia)B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(YhEZ input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End Qbw9.
Module QbwA.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbvS QbWY QbWX QbiO Qep Qbvt Qbvu Qbw9 QbRv Qbvp QmI QeO QzT Qbfu QDp QbWT QcI Qas QT QYJ Qan QzJ FrameIterationWork QaE Qos QQ Qai Qaz QJ QN QG Qap Qay Qd3 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEj input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysx x ->~Ysx t ->YZ x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->Yfk bs pl rows n bo arr tx log builder msg fence first(dec_clock t) ->QbiO.log_pending s t j ->YhEK YhDT s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(YhEi input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(YhEM input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time ltac:(lia) (Yog bs tx msg fence first x s eq_refl Ready) (proj1(proj2 Before)) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)B After(YjO _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout)Post(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep) (Yt9 _ x s eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)Joint Edge Bad Mid)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|].
destruct Pending as[Finish|(NC&_)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter&Accounts) &Ext) &Store) &Self) &LoadNo) &Sstore) &Logs) &Kill).
destruct Filter as(AfterMem&Bytes).
destruct AfterMem as((((Bytes0&NotEarly&Short&_) &_) &_) &_).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold YfS in Bytes;cbn[List.In]in Bytes.
unfold YhDT;cbn[List.In];lia.
Qed.
End QbwA.
Module QbwB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWa Qjl QbWT QT QU QcR Qcp FrameIterationWork Qa4 QbT Qcm Qbq QaR QQ QaH Qb6 Qac Qaz QaB Qbps QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma YhEk {F}(head a b:state 64 F):Qbq.driver_prefix head a ->Qbq.driver_prefix head b ->clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qbq.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y(IH ltac:(lia))Pr On ltac:(unfold C;lia)Step). }
exact(YgLa head C a b(Trace a A(N.le_refl _))B(fun _=>eq_refl)ltac:(lia) (eq_sym Eq)).
Qed.
Lemma YhEl {F}(s t mid:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->evaluate(YeC,YaX s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->YbH s t k.
Proof.
intros C E W Sel Done.
destruct(Yahw _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YPR _ _ _ _ _ Body B)as(mid0&j&h&Select&J&Finish&H& ->).
change(evaluate(YeC,YaX s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct(Yahx _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- destruct(YUb _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yai2(Ybj(YaX s)pc)u n C Call N).
unfold Ybj,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
Theorem YhEm {F}(head mid b:state 64 F):mapped head ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->Y0j head mid b ->exists x z j,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,z) /\Yan Yar z=true/\ clock z=clock b/\Yj b=Yj z/\ source_work YE YR(dec_clock x)=Some j/\YbH(dec_clock x)z j.
Proof.
intros M Hit Done Run(pre&next&Pr&Enter&Iter&Next&_&_&Tick&_).
destruct(Yh2q head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcU(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YeC Ybo)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(YeC,?st)]=>change(evaluate(YeC,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaB YE YR(dec_clock x))as(j&W).
assert(Ident:z=next)by exact(YhEk head z next(prefix_next head x z Past On Step) (prefix_next head pre next Pr Enter Iter)Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _(conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(YhEl(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Ycl head x Past)))Step W Sel Done).
Qed.
End QbwB.
Module QbwC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbpr Qbpq Qbvt Qjl QT QU Qbe Qaqz QaF Qcp FrameIterationWork Qa4 QbT Qam QaX Qbq QaR QaH Qb6 Qaz Qb5 Qaf QJ Qab QahV QbF QY QN QG Qap QbHi Q1U.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma YhEn {F}(u x:state 64 F):follows_route dispatch_edges YR u Yz x ->exists pc,eval u(Ybb(strlit "ev")0)=Some pc/\x=Ybj(YaX u)pc.
Proof.
intros R.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=YaX u).
{ exact(Yh2h _ _ _ A). }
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
Lemma YhEo {F}(u x y z:state 64 F)j:follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->~YbH u z j.
Proof.
intros Path Code Call(mid&t&r&Step&Done&_).
destruct(Yh2i u x y Path Code Call)as(v&Sel&Frame&T&Keys).
rewrite Step in Sel;injection Sel as<-.
unfold Ya in Done;rewrite(Keys _(or_introl eq_refl))in Done.
pose proof(YaT u(strlit "done")(n2w 0))as Off.
unfold Ya in Off;unfold YaX in Done;rewrite Off in Done;discriminate Done.
Qed.
Import SourceSemantics.
  Theorem YhEp(start sys head a b:state 64 HostMemory.HostMemory) (op:word 8)codes:code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->Y0j head a b ->List.In(w2n op)codes ->~Yfd a op ->exists x y j,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ clock y=clock b/\Yj b=Yj y/\ source_work YE YR(dec_clock x)=Some j/\ YhEK codes(dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run(pre&next&_&_&_&Next&_&_&Tick&_)I Price.
destruct(YdXe _ _ _ _ system_body start sys a dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&Seen&R).
destruct(Yfdu start sys iter C Base Seen)as(h&x&Visit&Past&On&Eq).
assert(h=head)by(exact(YXI sys h head(YJ _ _ C _ _ Base)Visit Hd)).
subst h iter.
pose proof(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Base(reached_trans _ _ _ _ _ _ Hd At)))as Code.
destruct(Yh2j _ a b R Code Run)as(y&Step&Frame&T&Guard).
destruct(YaB YE YR(dec_clock x))as(j&W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _(conj T(conj(eq_sym Frame)(conj W _))))))).
- destruct(Yfe next Next)as(v&_&_&Pos).
unfold Yan in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)Yar)with(eval x Yar).
rewrite(proj2(N.eqb_neq _ _)Pos).
destruct(Yfe x ltac:(exact On))as(w&G&NW&_).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(YhEo _ _ _ _ j R Code Run)|].
destruct(YhEn _ _ R)as(pc&Pc& ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _(conj _ I)))).
+intro Early;apply Price;right;left;exact Early.
+intro Short;apply Price;right;right;exact Short.
Qed.
End QbwC.
Module QbwD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR QbwB QbwC Qbvt Qbuv Qjl Qas QT FrameIterationWork Qa4 Qbq QaR QQ QaH Qbd QeY Qaz Qb5 QJ QN QG Qap.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Ye0 x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEq(start sys head:S)cut codes:let main:=Yh guestFn_process_unchecked_system_transaction in code start=Yi ->mapped head ->reached QG.entry_call start main sys ->reached main sys driver head -> (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut ->source_work YE YR(dec_clock x)=Some j ->YhEK codes(dec_clock x)y j ->RH y) ->YhCi bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(YhEm head a b Mh Hit Done Run Origin)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Clean).
exact(Y4x bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work(or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~Yfd a op ->RH b).
{ intro Price.
destruct(YhEp start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Case).
exact(Y4x bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End QbwD.
Module QbwE.
Import Qbir.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvt Qjl QT Qcp FrameIterationWork Qa4 QbT QaX Qbq QaR QaH Qaz Qb5 QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Import Qbiq Qbbn Qcp QbbM Qb5 Qxf QEM QQ Qgp QbvS QlQ Qbc0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEr(s t:S)j:mapped s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YhEK YhDT s t j ->YbH s t j \/YV2 s t.
Proof.
intros M Run W[Finish|(NC&pc&op&Pc&Fetch&NE&NS&Bytes)];[now left|right].
destruct(YlZ s t j(proj1 M)Run W)as[Finish|(q&u&byte&k&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Ykn _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=Ybj(YaX s)pc)in*.
assert(Early:~YsF en op)by exact NE.
assert(Short:~Yss en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold YhDT in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YGL YMz]in*;lia).
exact(YgpR op Launch Test).
Qed.
End QbwE.
Module QbwF.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QZ Qgz Qhw FrameIterationWork Qa4 Qbq QaR Qbz QAt Qa3.
Import Qbvo Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhEs(s:S):Prop:=forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.
Lemma YhEt(s t:S):Yx t=Yx s ->YhEs s ->YhEs t.
Proof.
intros Eq Old;unfold YhEs,saved_mark,Yl.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.
Lemma YhEu(entry final t:S)child cr sp prev:w2n cr+104<=w2n child ->w2n sp<=w2n prev ->Yl entry cr 48=panSem.Word sp ->Yl entry cr 8=panSem.Word prev ->FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->Yei entry final child cr ->Yx t=Yx final ->YhEs t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(YhEt final t Back).
intros r R;rewrite C in R;injection R as<-;right.
change(w2n(theWord(Yl final cr 48))<=w2n(theWord(Yl final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->Yl final cr i=Yl entry cr i).
{ intros i B D;exact(Obs _(Y7l child cr cr i Gap(or_introl eq_refl)B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End QbwF.
Module QbwG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QD7 Q2f Qma QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Definition YhEv {F}(s:state 64 F)ev:Prop:=forall top,Yn s top ->forall b len,YeO s ev b len ->24<=len/\w2n b+len<=w2n top.
Lemma YhEw {F}(s:state 64 F)ev tab k n o c size stride:Yl s ev 136=panSem.Word tab ->Ynq s tab k n o c size stride ->YhEv s ev.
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
- change(w2n Yy)with scratchStart in A;lia.
- unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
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
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qbvp QbwG QAt QfC Qma QZ QD7 QDE QT QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhEx(s:state 64 HostMemory)ev rec tail:packets_ordered s((ev,rec)::tail) ->YcF s ev rec ->YyV s tail ->Yf8j s ev tail.
Proof.
intros(_&Order) (tab&ok&on&oo&oc&size&stride&Pub&R& (Lo&ON&NK&KT&_) &_)Tl tab0 st Tab St Sm p r b len I Rel a(Base&Bound).
rewrite Pub in Tab;injection Tab as<-.
destruct(Yf8i _ _ _ _ _ _ _ _ R)as(S8&SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst st.
destruct(Tl p r I)as(d&k&n&o&c&z&w&Pd&Rd&_).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&Hp&_&Limit) &_).
pose proof(YhEw s p d k n o c z w Pd Rd hp Hp b len Rel)as(_&End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold YtG;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
assert(Seg:YeO s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
pose proof(Order _ _(or_introl Seg)p r I b len(or_introl Rel))as Earlier.
unfold YtG;repeat split;left;lia.
Qed.
End QbwH.
Module QbwI.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QYz QkL Qbrr QbWa Qbvp QbwH QZ Qhw QfC QbN QaG QbF0 Qbz QAt QbE0 Q4y QeC Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Definition YhEy(t:S)ev rec:=exists l,YDQ t ev rec l/\Yl t ev 88=panSem.Word l.
Lemma YhEz(start s t:S)ev rec tail root stack bs tx msg fence first:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yms s t ev rec ->YVa start t ->Ysx t ->Yu2 t ev rec tail ->parked_packets t tail ->Ycx t bs tx msg fence first((ev,rec)::tail) ->YhEy t ev rec -> (~YF t ev ->~YIG t/\ forall c r,YF t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YcF t c r/\YhEy t c r) ->Ywj start t bs tx msg fence first/\ forall c r frames,YaH t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N(Obs&_&Route)Bank Order(Fp&Tl&Sep)Park Res Parent Child.
pose proof(Yqt s t ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Sp.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(l&Place&Slot).
split.
+exact(YfX2 start t ev rec tail l bs tx msg fence first Bank(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+intros c r frames(E&R&Chain).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;now left.
- assert(Diff:~YF t ev).
{ unfold YF in*;intro E;rewrite Et in E;injection E as<-.
destruct(YaL _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Child Diff)as(Empty&Ready).
destruct(Ready child fresh Et Ct)as(Full&l&Place&Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaH t child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(Yf8Z t ev rec tail Fp Tl)as All.
split.
+refine(YfX2 start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All(YhEx t child fresh _(proj1(Order _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Park))).
destruct Res as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
*injection Pair as<- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
*exact(Kept p r I b len Rel).
+intros c r frames(E&R&Chain).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t child fresh _ Ch _ Chain)as Eq;injection Eq as<-;now right.
Qed.
End QbwI.
Module QbwJ.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QnC Qbvp QbRt Qgz Qhw Qaa FrameIterationWork Qa4 QbN QaG Qbq QaR Qbz QAt Qab Qa3 Qio Qsf.
Import Qbrr QbWa QbYk QwD Qbvo.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbvq.
Import Parameters.
  Lemma YhF0(s t:S)ev rec tail root stack:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yu2 s ev rec tail ->Ysx s ->Yms s t ev rec -> (forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YF t ev ->~YIG t/\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->Ysx t.
Proof.
intros C N Pack Old(Obs&_&Route)Cells Fresh.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YgRH s t ev rec Fr(proj1 Pack)Cells)as Parent.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- intros e top rest(E&R&Chain).
destruct(YaL _ _ _ N)as(((_&Roof&_) &_&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqt s t ev rec _ _(proj2(proj2 C)) (proj1(YqG _ _ _ _ _ N))Obs)as Sp.
assert(High:YpI s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymx t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(YhE3 s t ev rec tail root stack N Obs(proj2(Old ev rec tail C)))].
apply(YhE6 s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
+injection Pair as<- <-;exact Parent.
+destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y4h s t ev p r High Fp Above(Full p r I)).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro E;rewrite Et in E;injection E as<-;lia. }
refine(YhEA s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct(proj2(Fresh Diff)fresh Ct)NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End QbwJ.
Module QbwK.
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
Import Qbrr QT QU Qf6 Qgz Qub Qem QaF Qaa Qao QaG Qfo QQ Qbd Qaz QJ Qab Qa9B QgH QN QKi Qap QfN QbwF QbwI Qa6 QZ QDb Qbz.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbrs QbWa QbwJ Qbvp Qbvq QAt QbAf QfC Qae QwD Qbz QbN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbW.
Definition Y7q(t:S)ev rec:=YhEy t ev rec/\ (YF t ev ->YaC t ev rec) /\ (~YF t ev ->forall base stack tail,nested_frames base stack((ev,rec)::tail) ->YfE1(memory t)ev rec tail=true).
Definition Y3I(a y:S)ev:=forall p,Yev a ev p ->scratchStart<=w2n p ->memory y p=memory a p.
Definition YhF1(s t:S)ev rec:=Yms s t ev rec/\ Y7q t ev rec/\ Y3I s t ev/\ (~YF t ev ->~YIG t).
Definition YhF2(s t:S):Prop:=Ysx t/\ forall ev rec tail,YaH s ev rec tail ->YhF1 s t ev rec.
Theorem YhF3 op main(start a out:S)ev rec tail root stack hp:YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yu2 a ev rec tail ->Ysx a ->Yn a hp ->scratchStart<=w2n rec ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Yms a y ev rec/\Y7q y ev rec/\Y3I a y ev/\(~YF y ev ->~YIG y/\YhEs y)) -> (forall h y exn,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yr1 a y ev rec/\Y7q y ev rec/\Y3I a y ev) ->evaluate(Yz,a)=(None,out) ->Ysx out/\YhF1 a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:Y7q out ev rec/\Y3I a out ev/\ (~YF out ev ->~YIG out/\YhEs out)).
{ destruct Aux as(Placed&Aux).
pose proof(Yh68 op main start a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R)) (fun h y ex V E R=>proj1(Failed h y ex V E R))Call)as Meter.
exact(conj(YhF0 a out ev rec tail root stack C N Pack Old Meter(proj1 Aux) (proj2 Aux)) (conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN0 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNr op Valid))as Fn.
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAR main start en z op _ _ rv(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y7q(Yj z)ev rec/\Y3I a(Yj z)ev/\ (~YF(Yj z)ev ->~YIG(Yj z) /\YhEs(Yj z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(YAQ main start en z op _ _ exn(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:Yr1 a z ev rec/\Y7q z ev rec/\Y3I a z ev).
{ change(Yr1 a(Yj z)ev rec/\Y7q(Yj z)ev rec/\Y3I a(Yj z)ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad& ((l&Pl&Slot) &Still&_) &Keep).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y7q(Yj out)ev rec/\Y3I a(Yj out)ev/\ (~YF(Yj out)ev ->~YIG(Yj out) /\YhEs(Yj out))).
rewrite End;split.
{ change(Y7q u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold YF;rewrite Keys by(now left);exact Ez. }
intros _;exact(Y93 entry u ev rec err v Mz Fe Gap(Still Ez)Arg Exec). }
assert(Same:forall i,List.In i[8;88;232] ->Yl u ev i=Yl z ev i).
{ intros i I;unfold Yl;apply Words;split.
- intros off Off SameAddr;apply YdC in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(Yf8v a ev rec hp p(Yfi a ev rec(proj1 Pack))Fe Hp Low Own).
+intros No;exfalso;apply No;change(YF u ev);unfold YF.
rewrite Keys by(now left);exact Ez.
Qed.
End QbwK.
Module QbwL.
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
Import Qnd Qbrx Qbsj QnK QbWX Qep QPb QzT Qbti QbuF Qbfu QDp QcI Qas QT Qan QaF FrameIterationWork Qa4 QbT QaG Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qac Qai QJ Qab QY QN QG Qay Qar.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo Qfo QmI QbE Qem Qbur QbwK QbWa Qbvq Qbvp QbbM QbN Qbz QAt QdU Qe0 QhM QbwF QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhF4 lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->Ysx x ->YV2(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybj(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yj en=Yj x ->List.In(w2n b)[240;241;242;244;245;250] ->YaH x ev rec tail ->Yae x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y7q z ev rec/\Y3I en z ev/\(~YF z ev ->~YIG z/\YhEs z)) ->YhF2 x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Old(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
assert(C:YaH x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(Ygk x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr)))).
enough(Facts:Ysx u/\YhF1 en u ev rec).
{ split;[exact(YhEE u y End(proj1 Facts))|].
intros e2 r2 rest(E2&R2&_).
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
change(YhF1(Yj x)(Yj y)ev rec);rewrite End;exact(proj2 Facts). }
refine(YhF3(w2n b)Yz en en u ev rec tail root stack hp(conj E(conj R(YhF x en ev rec _ eq_refl Spill)))Nest(proj1(proj2 Xe)) (YhEE x en eq_refl Old)Hp(YcS x ev rec Live)Bytes(reached_root _ _)Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;pose proof(YhCX start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;pose proof(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl&Hot&_).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End QbwL.
Module QbwM.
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
Import Qbk7 Qbc0 QbWX QmI QbWV Qbft QbbM QJD Qbm6 Qbbi Qbbj QDp Qbm8 QbmM Qbm7 Qbmi QZ QfC QbN QaG QQ Q4y QeC Qa3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhF5(s t:S)p:Prop:=Yl t p 88<>Yl s p 88 \/Yl t p 136<>Yl s p 136 \/ (exists tab i,Yl s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yl t tab i<>Yl s tab i) \/ (exists l i,Yl s p 88=panSem.Word l/\List.In i[0;16] /\Yl t l i<>Yl s l i).
Lemma YhF6(s t:S)p prev bs pl tx msg fence first:Ycx s bs tx msg fence first[(p,prev)] ->YcF s p prev ->Ykq s bs tx msg fence first p ->~YKt s p msg -> (YgLN t p msg ->cache_step s t pl bs msg) ->YKt t p msg ->YhF5 s t p.
Proof.
intros Single Pk Log Clear Step Bad.
apply NNPP;intro No.
pose proof Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(L:Yl t p 88=Yl s p 88)by(apply NNPP;intro N;apply No;now left).
assert(T:Yl t p 136=Yl s p 136)by(apply NNPP;intro N;apply No;right;now left).
assert(D:forall i,List.In i[32;40;48;80] ->Yl t tab i=Yl s tab i).
{ intros i I;apply NNPP;intro N;apply No;right;right;left;exists tab,i;auto. }
assert(V:forall l i,Yl s p 88=panSem.Word l ->List.In i[0;16] ->Yl t l i=Yl s l i).
{ intros l i Sl I;apply NNPP;intro N;apply No;right;right;right;exists l,i;auto. }
destruct Bad as[Conflict|(l&Sl&Tiny)].
- destruct(Step Conflict)as(hp&ws&item&next&Ptr&Live&Loc&Carry&New).
refine(YgrG s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc(fun C=>Clear(or_introl C))Carry New _ Conflict).
intros b len[Seg|(l&cap&Sl&Data&Size&Rest)].
+left;exact(YCc s t p tab b len Name T D Seg).
+right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.
Definition YhF7(s t:S)pl bs p:Prop:=Ygvn s t pl bs \/YhF5 s t p \/ (~YF s p/\forall r,~Yyu s r p).
Theorem YhF8 start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb p:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 s msg ->YKt t p msg ->YhF7 s t pl bs p.
Proof.
intros EqWs Cs(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read((Logs&_) &Clean&Capacity)Clear Loss.
destruct(classic(Ygvn s t pl bs))as[Change|No];[now left|right].
assert(Step:YgLN t p msg ->cache_step s t pl bs msg).
{ intros(w&next&_&_&_&_&New&_).
destruct Cs as(ws&item&_&_&PW&Placed&Loc& (Cache&_) &_).
pose proof Cache as(hp&Ptr&_&_&_&K& (_&At) &_&Base&_).
pose proof New as(_&_&_&_&_&Kw&_).
rewrite EqWs,K in Kw;injection Kw as<-.
destruct Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
unfold Yl in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(descriptor_same s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:YaH s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l&_& (Active&Tf&_) &_) &_).
destruct(Chain e top tail C)as(owns&T&R).
destruct(classic(YF s p))as[A|Not].
- left;unfold YF in Act,A;rewrite Act in A;injection A as<-.
refine(YhF6 s t e top bs pl tx msg fence first _ Active(Logs e Act)_ Step Loss).
+exists owns;split;[exact T|];intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=top);now left.
+intros[Bad|(v&V&Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_&_&_&_&_&_&_&_&_&_& (u&d&_&_&Sl& (D&_) &_) &_).
rewrite V in Sl;injection Sl as<-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,Yyu s r p))as[(r&Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev&rec&fs& (A&B&Ch) &Edge).
unfold YF in Act;rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Ymx s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(YgWl root stack e top fs r p N Edge)as(prev&I&_).
refine(YhF6 s t p prev bs pl tx msg fence first _(Tf p prev I) (proj2(proj2(proj1(Read r p Park)))) (Clear r p Park)Step Loss).
exists owns;split;[exact T|];intros q v[E|[]];injection E as<- <-;apply R with(r:=prev);now right.
Qed.
Lemma YhF9(start a y:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:mapped a ->YV2(dec_clock a)y ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->Ywj start a bs tx msg fence first ->YV1 bs tx msg fence first a ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY a bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 a msg ->Yyu y r0 p ->YKt y p msg ->Yza(dec_clock a)y(fun _ h t _=>Yyu t r0 p/\YKt t p msg/\YY7 h t pl bs msg r0 p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(YgwR start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p M Launch Post Res Saved Clear Edge Loss)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr& (Park&Damage&Writer&Eq) &Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj(conj Park(conj Damage(conj Writer(conj Eq _))))Suffix))))))))).
refine(YhF8 start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End QbwM.
Module QbwN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnC QbwM Qbbi Qbbj QbmM QbdT QZ Qaa Qao QfC QbN Qbz Qa3 Qsf.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhFA(s t:S)p:Prop:=Yl t p 136<>Yl s p 136 \/exists tab i,Yl s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yl t tab i<>Yl s tab i.
Lemma YhFB(s t:S)ev p prev:YpI s t ev ->YH p ->w2n ev+280<=w2n prev ->YcF s p prev ->~YhF5 s t p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yl t q i=Yl s q i).
{ intros q i H Bound;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u&i&U&I&Bad)|(u&i&U&I&Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
Qed.
Lemma YhFC(s t:S)ev rec tail root stack child next r p pl bs:YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyV s tail ->YaH t child next((ev,rec)::tail) ->YBT s t ev rec ->Yyu t r p ->YhF7 s t pl bs p ->Ygvn s t pl bs \/ (r=next/\p=ev/\YhFA s t ev).
Proof.
intros C N Full(Act&Cur&Spill) (Hi&_&Log&Slots) (ch&cr&rest& (A&B&Sp) &Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Ymx t child next _ Spill _ Sp)as Same;injection Same as<-.
destruct Edge as[Eq|Older].
- injection Eq as<- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l&i&L&I&Lost)]]]|(No&_)].
+exfalso;apply Bad;apply Slots;now left.
+now left.
+now right.
+exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+exact(False_rect _(No(proj1 C))).
- exfalso;destruct Damage as[Change|(_&No)].
+destruct(YgWl root stack ev rec tail r p N Older)as(prev&I&_).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap&Fr).
exact(YhFB s t ev p prev Hi Fr Gap(Full p prev I)Change).
+apply(No r);exists ev,rec,tail;auto.
Qed.
End QbwN.
Module QbwO.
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
Import Qbdm QbdW Qbdk QZ Ql3 Qa2 QbW Qcl Qc5 Qaa QbK Qao QaG Q29 Quc QQ Qjv QgM Qp2 Qac Qbm Qqp Qjr QJ Qab Qaj Qju Qk6 QY QN QG Qk5 QUa Qar QbwF QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFD input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ymv s ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhEs t/\~YF t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjY ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ygc1 s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(Ygcc Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7W en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygcd Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5E en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVt en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(Q:YiQ entry msg).
{ exact(YdDR site entry msg(w2n msg)Room(N.le_refl _)(YBf site entry Msite Men)HighCell(Qt Quiet)). }
destruct(Ygck input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhEu entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yl;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YF in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yo in H by lia;lia.
Qed.
Lemma YhFE input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ymv s ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(YhFD input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End QbwO.
Module QbwP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbYa QbwN QbYl QbYc QdU Qaa Qbz QwD Qaj QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFF(s pre en t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yx pre=Yx en -> (forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory en a) ->~YhFA s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Packet:forall a,Yev s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y8Q s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls&_&Cell).
destruct(YFC s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab&k&nod&ord&cap&size&stride&Tab&_& (A&B&C&D&E) &_&Above&_).
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,Yev s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->scratchStart<=w2n a ->memory t a=memory s a).
{ intros a Own Low High F.
rewrite(Upper a Low),<-(f_equal fst Data:memory pre=memory en);[exact(Packet a Own F)|].
intros i I Eq;subst a;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;cbn in I;lia).
cbn in I;lia. }
intros[Lost|(u&i&U&I&Lost)].
- apply Lost;apply Keep.
+left;exists tab;split;[exact Tab|right;now left].
+rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Tab in U;injection U as<-.
assert(Small:i<=80)by(cbn in I;lia).
assert(Off:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply Lost;apply Keep;try lia.
left;exists tab;split;[exact Tab|right;right;left;lia].
Qed.
End QbwP.
Module QbwQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QcD Qbdl Qbft QbYl QDp Qbm8 Qbm7 QbdT QbW QbN QaG QhM Qaj Q4y Qa3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFG(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec ->YaC pre ev rec ->YBT s pre ev rec ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->Yx0 t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_) ((Et&Ct&_) &_)Up(_&_&Cache)Eq D B r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaH s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Y9m s pre ev rec tail root stack Cs N Up)as U.
pose proof(YhF pre t ev rec _(eq_sym Mem)U)as V.
pose proof(Ymx t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
pose proof(Yp4 pre t ws item(proj1(Cache ws item kb Prefix)) (eq_sym Eq)D B)as New.
refine(YgvK s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _(Chain ev rec tail Cs)Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite<-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End QbwQ.
Module QbwR.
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
Import QNt QZ QbW Qbz QCf Qa3 QDb.
Open Scope N_scope.
Import ListNotations.
Lemma YhFH {F} (s t:state 64 F)ev rec tail base stack:nested_frames base stack((ev,rec)::tail) ->YaC s ev rec ->Yi5 s ev -> (forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i) ->YfE1(memory t)ev rec tail=true.
Proof.
intros Nest((E&_&_&b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&_) & (b' &c' &ptr&B' &C' &_&Bound&Side) &_)Fits Keep.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold Yi5,Ybn in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite<-(Keep 8 ltac:(cbn;auto))in B.
rewrite<-(Keep 16 ltac:(cbn;auto))in H.
rewrite<-(Keep 232 ltac:(cbn;auto))in C.
unfold YfE1;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(YdzB t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(Yl t ev 8)));rewrite B;exact Floor.
Qed.
End QbwR.
Module QbwS.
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
Import QI2 QbYc Qas QdU Qaa Qao QaG Qfs Qbz Qbd QwD QN QbYa.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwK QbYl QbWa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhFI:YsR pre t ev ->Y3I s t ev/\YF t ev.
Proof.
intros Tail.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y8Q s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1 Ok rec x Fr Gap Cls Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFJ: (forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y3I s t ev.
Proof.
intros Upper q Own High.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
destruct(Y8Q s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
rewrite Upper by(first[exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End QbwS.
Module QbwT.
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
Import QCi QI2 QbYc Qas QdU Qaa Qao QaG Qfs Qbz Qbd QN QbYa QdZ Q62 QbwR QCf QbW.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwK QbYl QbWa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ Qkj QbwI QN4.
Lemma YhFK(s t:S)ev rec tail l:YH ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s -> (forall a,YeR ev rec a ->Ye9 ev rec a -> (forall i,List.In i Ykh ->a<>(ev+n2w i)%w) ->cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->Y3I s t ev ->Y7q t ev rec.
Proof.
intros Fr Gap(Stack& (Full&_) &Pl&L)Watch Keep.
destruct Fr as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab&keys&nodes&ord&cap&size&stride&Name&_& (Ord&Node&Keys&Low&_) & (log&data&count&lim&Log&_&_&Fit&_) &Bound&Before&_).
rewrite L in Log;injection Log as<-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:Yl t ev 88=panSem.Word l).
{ unfold Yl;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite Yo in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold YeR,YmS,YNQ;repeat split;try lia;try(apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold Ykh in I;cbn[List.In]in I;intuition lia.
- split;[exact Stack|split;[|reflexivity]].
intros base c Bb Cc;specialize(Pl base c Bb Cc);lia. }
split.
2:{ pose proof(proj1(Window l H ltac:(lia)))as Live;split;[intros _;exact Live|intro No;exfalso;exact(No(proj1(proj1 Live)))]. }
exists l;split;[|exact Slot].
intros base c Bb Cc.
destruct(Window l H ltac:(lia))as(((_&_&_&b&height&limit&fp&top&W&_&V&_&Size&_) & (bb&cc&sp&B0&C0&_&_&Side) &_) &_).
rewrite Bb in B0,W;rewrite Cc in C0,V;injection B0 as<-;injection W as<-;injection C0 as<-;injection V as<-.
destruct Side as[Below|Above];[right;lia|].
destruct(N.le_gt_cases(w2n base) (w2n l+16))as[In|After].
- pose proof(proj1(proj2(Window base Above ltac:(lia)))base c Bb Cc);lia.
- assert(F:w2n(l+n2w 16)%w=w2n l+16)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1(proj2(Window(l+n2w 16)%w ltac:(lia)ltac:(lia)))base c Bb Cc);lia.
Qed.
Import QbwS Qa6.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhFL:YsR pre t ev ->Y7q t ev rec.
Proof.
intros Tail.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
refine(YhFK s t ev rec tail l Fr Gap X _(proj1(YhFI s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away(proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.
Lemma YhFM:YaC pre ev rec ->Yi5 pre ev -> ~YF t ev -> (forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y7q t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Mid:Y3I s pre ev).
{ intros q Own High.
destruct(YFC s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
destruct(Y8Q s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(YhFK s pre ev rec tail l Fr Gap X(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell))Mid)as((v&P&V) &_).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yl t ev i=Yl pre ev i).
{ intros i B A D E;unfold Yl;apply Upper.
- destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(QbwR.YhFH pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End QbwT.
Module QbwU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbYi QbYc QbDw QFI QPc QbWa QbYb QbWf QT Qao QaG QaM QQ QbM Qjy Qbd Qac Qai QJ Qab Qaj Qly QY QN QG Qk5 QFf QbwF QbwT QbwI QCf.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwS QbwK QbwO QbYl QbYa QbW Qbz Qae QdU Qbed Qah Qaa Qar Qfs QwD.
Lemma YhFN input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->lower<=clock t -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(Ydw(Yh f),h)=(rr,pre) ->YaZ rr ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall pre,evaluate(Ydw(Yh f),h)=(None,pre) ->Yi5 pre ev) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y7q t ev rec/\Y3I s t ev/\(~YF t ev ->~YIG t/\YhEs t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(Ydw(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaC en ev rec).
{ intros pre en rr Pre L Data.
apply(YeB pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwD.Yev s ev(ev+n2w 88)%w)as Own.
destruct(YFC s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8Q s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(Ydw(Yh f),h)=(rr,pre) ->YaZ rr ->YsR pre t ev ->Y7q t ev rec/\Y3I s t ev/\(~YF t ev ->~YIG t/\YhEs t)).
{ intros pre rr Pre L Tail.
destruct(YhFI s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhFL s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybl en ->evaluate(Ybl,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya8 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f))=fst(Ylp(Ypv op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value& ->)|(exn& ->)].
- destruct(YfR2 op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(YgQz h pre en mid post fin t f ev flag value Mh Prefix Data R(YgQt en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
+refine(YhFM s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix)_ _).
{ unfold YF;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(YhFD input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhFE input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
+split.
*refine(YhFJ s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhFE input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
*intros _;split;[|exact(YhEt mid t(f_equal(@Yx _)Eq) (proj1(YhFD input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgLu input ctxt s0 k en mid ev rec[]D Reach A Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q)E(YgLq t mid(f_equal(@Yx _)Eq)Bad)).
intros a I;inversion I.
- destruct(YfR3 op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre&en&mid&Prefix&Data&R&Q&E&F)].
+exact(Reject t _ Early eq_refl(Y0w t ev)).
+pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A&Cur&Empty&_).
exact(Reject pre None Prefix Logic.I(YgR5 h pre en mid t f ev exn Mh Prefix Data R A Empty(Ga en mid _ R E)E F)).
Qed.
End QbwU.
Module QbwV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyu QXm Qbk2 QFj QDp Qas QaE Qae.
Open Scope N_scope.
Lemma YhFO {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After(hp&stop&Frame&Keys&Hi) (ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_&_&_&top&_&_&_& (Ht&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in H,Ht;rewrite H in Ht;injection Ht as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(Ygr9 x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(YxE x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End QbwV.
Module QbwW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7I QFa QVX Qbmq QDp QbWT Qas QT QkX QbW Qan Qah QaE Qyl QQ Qa9 QeY Qac Qai Qaq QJ QaV Qly QY QN QG Qay Qak.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFP address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(YgYT input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YgC _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(Ygww address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(YeB x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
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
Import Ast HostMemory.
Import QnC QeU Qbc QgS Q73 QCi Qblu QNq QFa Qbbs QN5 QbYY QBj QZ QT QqB QdZ Qcl Qaa Qao QaI Qb9 QaG QbE Qfs Qbn QsY Qqh QAe QQ Qjy QfP Qff Qac QFT Qaq QbD Qaj Qbu QlW Qly QCf QN Qak Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Lemma YhFQ(x z:state 64 F)dst val r:Ywn[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->Yi5 x ev ->Yi5 z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
apply(Y1A x z ev Fits);intros j J;unfold Yl;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yi5 x ev).
Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpI;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.
Theorem YhFR(e:state 64 F)stmt bnd extra special suffix:Yjp special(effect_function bnd 5)suffix=true -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yej stmt e Inv q) ->Yej stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(Y1A x z ev Fits);intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Inv T0 _(Yp0 _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix&W) &Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcP f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgXG _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(Y1A x z ev Fits);intros i I;unfold Yl.
apply(YeQw x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygud x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(Y1A x z ev Fits);intros i I;unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros i I;rewrite<- (W i I);unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgXr ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMB o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Yni q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as((Ix&W0) &Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(YhFQ x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl Fits). }
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YfxF x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YhFS(e y:state 64 F)stmt bnd extra special: (exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\ Yjp special(effect_function bnd 5)suffix=true) -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Inv site f args) -> (forall q,special q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yej stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(Ygue e y key sh es tail ev rec Entry M Fr St entry_transfer _(YhFR e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es M(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywr stmt e ev rec M Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgXG stmt e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
Theorem YhFT(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,YdB Yia f=true ->YN site f args ->YcR(Ydw(Yh f0))e Inv site f args) ->Entry e ->evaluate(Ydw(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YhFS e y _ YsJ(fun _=>false)Yni _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End QbwX.
Module QbwY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qblu Q7I Qq0 QZ QT QkX Qe0 QbW QiH Qan Qaa Qao QbE Qah Qzn QaU Qyl QQ Qa9 QeY QhK Qac Qai Qaq QJ Qly QCf QY QN QbH0 QG Qak Qar.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFU(x z:S)ev:YH ev ->Yi5 x ev -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->Yi5 z ev.
Proof.
intros(L&H&_)Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(Y1A x z ev Fit);intros i I;unfold Yl;apply K.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFV(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaC x ev rec ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yi5 x ev ->Yi5 z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros Fits;apply(Y1A x z ev Fits);intros i I;unfold Yl;apply Hz.
all:pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;try(intro Eq;apply(f_equal w2n)in Eq);rewrite ?Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFW input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->YH ev ->Yi5 x ev ->Yi5 z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YgC _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros(_&H&_)Fits;apply(Y1A x z ev Fits);intros i I;unfold Yl.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfd1 input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End QbwY.
Module QbwZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbYd QbYe QSu Qbmy QDp Qq0 Qas QT QiH Qao QbE Qzn QaE QaU Qfs QsF Qml QQ QhK Qaq QJ QN QG Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section Writers.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhFX(x t:S)ev rec addr site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec addr ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkB x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:Yxi x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(YY3 start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_&_&Data).
apply(YgxC start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
pose proof LayoutX as(_&_&_&_&_&_&_& (_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_) &_).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.
Lemma YhFY(x z:S)ev rec a args p ls rt r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkB x bs pl rows n bo arr tx log builder msg fence first ev ->Yae x ev ->YZ x ->cellP x ev rec a(memory x a) ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGu(set_locals ls(dec_clock x))ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:Yvr x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y6N x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_&Data&_) &_).
apply(YgxC start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y40 en z ex(proj1 M)Body). }
intros ws Low Top.
exact(YgxD en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M(proj1(proj1(proj1 Cell)))Fr(YP2 x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)Arg Body Low Top).
Qed.
End Writers.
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
Import Ast HostMemory.
Import QCi Qblu QbwV QbYf Qbbr QbWk Q7I QbcB QPb QYM Qbd3 QXm QbdY QbwW QFa QVX Qbmv QI2 QbwX QbwY QbYd QbYe QSu QN5 QbwZ QDp QbWT QbYr Qas QZ QT QkX Q0w QDd QbW Qan Qao Qb9 QbE Qah QaE Qfs Qqh QdH Qml QQ Qa9 QfP QeY Qac Qai Qaq QJ Qab Qaj Qly QCf QY QN QG Qay QCI Qak QAR QbS4 Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhFZ start h pre f0 ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygc5 bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z) /\(Yi5 x ev ->Yi5 z ev)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yi5 pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec) /\Yi5 pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhFT s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->Yi5 z ev -> (((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec) /\Yi5 z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX YgC _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhFV start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ym0 in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydw(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z') /\(Yi5 y ev ->Yi5 z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygc7 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgRX opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgR0 opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhFU x z ev Fr Fit High). }
3:{ exact(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yrd s x z rec Rx(YTp x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z/\Yi5 z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y4q en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y/\Yi5 y ev)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(Y1A u y ev Room);intros;unfold Yl;now rewrite(f_equal fst E:memory y=memory u)].
refine(Y0u start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhFO start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhFU u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(conj(Pass(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma YhFa input ctxt s0 k sys lower h pre f0 ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yi5 pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygc6 s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhFZ start h pre f0 ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(YhFP address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R&L).
refine(conj R(conj L _)).
exact(YhFW input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
End Qbwa.
Module Qbwb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbdm Qbdl QbdX QbwM Qbd8 Q19 QmI Q7I QbYu QbdA QbwN QbnD QbdY QbdZ QbwO Qbg1 QFa QVX Q8s Qbbi QbwP QSu QDp QbWT Qbmh Qbm7 QbwQ QbdT Qbdi QcI Qas QT Qan QaF FrameIterationWork QaG Qfo Qah Qzy QaE Qos QQ Qbz Qac Qai QJ Qab QY QN QG Qay Qar.
Import QbwU QbwK QbWa QbM QbwF QbwI Qbwa Qbfu QdJ.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhFb input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y7q t ev cont/\Y3I d t ev/\(~YF t ev ->~YIG t/\YhEs t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y7q t ev rec/\Y3I(Yj d)t ev/\(~YF t ev ->~YIG t/\YhEs t));rewrite Frame.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhFN input ctxt s0 k lower(dec_clock x)h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qbwa.YhFa(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre(Yax op)ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj TxOrder(proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygau input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(Ygar(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRp(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgRZ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qbwb.
Module Qbwc.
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
Import Qnd Qbrx Qbsj QnK QbWX Qep QPb QzT Qbti QbuF QDp QcI Qas QT Qan QaF FrameIterationWork Qa4 QbT QaG Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qai QJ Qab QY QN QG Qay Qar.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo Qfo QmI QbE Qem Qbur QbwK QbWa Qbvq Qbvp QbbM QbN Qbz QAt QbwL Qbwb QbwF QbwI Qbfu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhFc lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->Ysx x ->YV2(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybj(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yj en=Yj x ->List.In(w2n b)[240;241;242;245] ->YaH x ev rec tail ->Yae x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y7q z ev rec/\Y3I en z ev/\(~YF z ev ->~YIG z/\YhEs z)) ->YhF2 x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhF4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhFb bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yog bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Quiet Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qbwc.
Module Qbwd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFa QVX Qbmq QDp QbWT Qas QT QkX QbW Qan Qah QaE Qyl QQ Qa9 QeY Qac Qai Qaq QJ QaV QY QN QG Qay Qak QbdB Q7I Qao QyV Qbo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFd address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb5(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(Ygax input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(Ygww address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(YeB x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End Qbwd.
Module Qbwe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVy QCi QFG Q7I QbcB QPb Qbfw Qbg8 QdA QFa QKN QSu QDp Qas QyV QT QU QkX Qan Qaa Qao Qbo QaG Qfo Qah QaE Qgo Qfs Qml QQ Qa9 QYK Qac Qai Qaq QJ Qab QY QN QG Qak Qar Qad Qbg9 QbmX QgL Qbn7 Qyu Qfg QbmS QaV QE4 QjI.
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
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhFe input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YkO bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb5(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(YgiU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_& ((Rz&Cz) &_) &_) &_).
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof LiveX as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:Yr8 x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
destruct Names as[->| ->].
- destruct(YgiS bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1X s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yem en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Ygvx input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Ycj en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlY en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygw4 input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYl op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YgxZ ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qbwe.
Module Qbwf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qblu QbYZ QFa QbwX QbYv QKN QN5 QyV QZ QT QdZ Qaa Qao Qb9 Qbo QbE QVd QDc QQ Qjy Qac Q3F Qaq QbD QCf QN Qak Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yi5 x ev).
Theorem YhFf(e y:state 64 F)f0: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))e Inv site f args) ->Entry e ->evaluate(before_mark Yb5(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YhFS o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgRt extra YgRs _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold YgRt in B;apply andb_true_iff in B as[B Ne].
unfold YFk,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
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
all:(pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;destruct En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->;destruct state_charge_writes_checked as(A&K&Fw);pose proof(YHG(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep).
2:{ apply(Y1A x z ev Fits);intros i I;unfold Yl;apply Keep;intros j J Eq.
apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia. }
intros i I;rewrite<-(W i I);unfold Yl;apply Keep;intros j J Eq.
pose proof(YgXr ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qbwf.
Module Qbwg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi Qblu QbwV QuQ Qbwd Qbbr Qbwe QbWk Q7I QbcB Qbwf QbdB QPb QYM Qbd3 QXm Qbg9 QdA QFa QVX Qbmv QI2 Qblc QbwY QbYd QbYe QSu QN5 QbwZ QDp QbWT Qas QyV QZ QT QkX Q0w QDd Qe0 QbW Qan Qaa Qao Qb9 Qbo QaG Qfo QbE Qah QaE Qfs Qqh QdH Qml Qyl QQ Qa9 QfP QeY Qac Qai Qaq QJ Qab Qaj QCf QY QN QbH0 QG Qay QCI Qak QbS4 Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YhFg input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb5(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->YH ev ->Yi5 x ev ->Yi5 z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros(_&H&_)Fits;apply(Y1A x z ev Fits);intros i I;unfold Yl.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Yfd1 input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhFh input ctxt s0 k sys lower h pre op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcC bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\Yi5 pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygaw s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhFd address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YgiU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ylr s pre bs tx msg fence first ev rec a/\Extra pre) /\Yae pre ev/\YZ pre) /\record_words s pre rec) /\Yi5 pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhFf s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yi5 z ev -> (((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec) /\Yi5 z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhFV start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb5(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z') /\(Yi5 y ev ->Yi5 z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R&L).
refine(conj R(conj L _)).
exact(YhFg input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)| |].
2:{ apply(Y1A x z ev Fit);intros off Bound.
exact(proj2(proj2(Ygu1 off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(YhFe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRh op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgRg op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhFU x z ev Fr Fit High). }
3:{ exact(YhFY start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yrd s x z rec Rx(YTp x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb5(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z/\Yi5 z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y4q en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y/\Yi5 y ev)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(Y1A u y ev Room);intros;unfold Yl;now rewrite(f_equal fst E:memory y=memory u)].
refine(Y0u start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhFO start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhFU u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yrd s u y rec Ru(YTp u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yrd s x y rec Rx Kp)(conj(Pass(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yrd s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbwg.
Module Qbwh.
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
Import QJm QbdW Qbg4 Qbg7 Qbg6 Qbdk QZ QT Ql3 Qa2 QbW Qcl Qc5 Qaa QbK Qao Qjf Qbj QaG Quc QQ QbM Qjv QgM Qxz Qp2 Qac Qai Qbm QJ Qab Qaj Qju Qk6 QY QN QG QwY Qk5 Qae Qar QbwF QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFi input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YBk s ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhEs t/\~YF t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjY ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(Ygc1 s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(Ygcc Ybl s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaI en hp fp msg)by(unfold YaI;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJ6;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHC en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq6 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7W en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YH2 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVO en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygcd Ybl s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5E en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVt en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom(Ybt en msg 40)(Ybt en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXc en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygce en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YzI entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(YgiM s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbN _ _(YbK _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfRa en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuy opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbVY en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybt en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YgiQ input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhEu entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yl;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YF in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yo in H by lia;lia.
Qed.
Lemma YhFj input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YBk s ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
exact(proj2(proj2(YhFi input ctxt s0 k lower s t ev rec D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run))).
Qed.
End Qbwh.
Module Qbwi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgL QH1 QbWg Qbg4 QdA QFl QZ QT Qcf QcF QaG Quh QbM Qbd Qai QdC Qzv Qaf QJ QY QN QG Qk5 QbWf.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YhFk input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl s ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),u) ->lower<=clock u ->YBk s ->~YgLs s.
Proof.
intros D start U P Site Run Time Rows(en&msg&Context0).
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:YF en child)by(unfold YF;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yl en child 112=Word msg)by(unfold Yl;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient& (Tables&Ix&Fld&Links) &Log&From&To&A&B).
pose proof(Ysm s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,Yct bs tx anchor fence first s key ->Yct bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yci s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxh s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send&Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(YghH input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient D U P Pro Whole Cut Ev Fr Ptr Live(eq_trans Jr Log) (eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv) (Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_&_&Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(YbD _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _(YJ _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(Yftx input ctxt s0 k en w y rv a lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Order Exit).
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
Import SourceSemantics Parameters.
Import Qbn QbYi QbYc QPc QbWa QbWf QT Qao QaG QaM QQ QbM Qbd Qac Qai QJ Qab Qaj QY QN QG Qk5 QbwF QbwT QbwI QCf.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwS QbwK QbwO QbYl QbYa QbW Qbz Qae QdU Qbed Qah Qaa Qar Qfs QwD.
Import QbeU Q3q Qbwh Qbwi Qbk0 Qbg4 QyV Qbo QaM QbeS.
Lemma YhFl input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->lower<=clock t -> (f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall target u en,caller_path Yb5 target u(Yh f)h ->reached(Yh f)h Ybl en ->Yx en=Yx u ->YFD u en ->YBk en) -> (forall pre,evaluate(before_mark Yb5(Yh f),h)=(None,pre) ->Yi5 pre ev) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y7q t ev rec/\Y3I s t ev/\(~YF t ev ->~YIG t/\YhEs t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready Rows RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaC en ev rec).
{ intros pre en rr Pre L Data.
apply(YeB pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwD.Yev s ev(ev+n2w 88)%w)as Own.
destruct(YFC s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8Q s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->YsR pre t ev ->Y7q t ev rec/\Y3I s t ev/\(~YF t ev ->~YIG t/\YhEs t)).
{ intros pre rr Pre L Tail.
destruct(YhFI s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhFL s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybl en ->evaluate(Ybl,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya8 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywc input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(YgeN h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(Y0w t ev)). }
destruct(classic(YsR pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybl en ->YZ en).
{ intros en Here;destruct(evaluate(Ybl,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(Ygec f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
split.
- refine(YhFM s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I) (Stack pre pre None Run Logic.I eq_refl) (RoomFit pre Run)_ _).
{ unfold YF;rewrite(f_equal globals Back:globals t=globals mid);exact(proj1(proj2(YhFi input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhFj input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
- split.
+refine(YhFJ s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhFj input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
+intros _;split;[|exact(YhEt mid t(f_equal(@Yx _)Back) (proj1(YhFi input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgLt input ctxt s0 k en mid ev rec[]D Root Act Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_intror(YhFk input ctxt s0 k lower en mid D U P Root Call Le Live))Call(YgLq t mid(f_equal(@Yx _)Back)Bad)).
intros a I;inversion I.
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
Import Qbdv QmI Qbdt Q7I QbcB QPb Qbds Qbfu QbgA Qbg1 Qbg8 Q8s QDp QbWT Qbmh Qbm7 QbwQ Qbdi QcI Qas QT Qan QaF FrameIterationWork QaG Qfo Qah Qzy QaE Qos Qml QQ Qbz Qac Qai QJ Qab QY QN QG Qay QdJ Qar.
Import QbwF QbwI Qbwg.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwj QbwK QbWa QbuE QbM.
Lemma YhFm input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y7q t ev cont/\Y3I d t ev/\(~YF t ev ->~YIG t/\YhEs t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkO bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y7q t ev rec/\Y3I(Yj d)t ev/\(~YF t ev ->~YIG t/\YhEs t));rewrite Frame.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhFl input ctxt s0 k lower(dec_clock x)h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ _ Run Flow0).
3:{ intros pre Exec. exact(proj2(Qbwg.YhFh(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(Ygd3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgiT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygd0(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhB8(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qbwk.
Module Qbwl.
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
Import Qnd Qbrx Qbsj QnK QbWX Qep QPb QzT Qbti QbuF Qbfu QDp QcI Qas QT Qan QaF FrameIterationWork Qa4 QbT QaG Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qai QJ Qab QY QN QG Qay Qar.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo Qfo QmI QbE Qem Qbur QbwK QbWa Qbvq Qbvp QbbM QbN Qbz QAt Qbwc Qbwk QbwF QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhFn lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->Ysx x ->YV2(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybj(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yj en=Yj x ->List.In(w2n b)[240;245] ->YaH x ev rec tail ->Yae x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y7q z ev rec/\Y3I en z ev/\(~YF z ev ->~YIG z/\YhEs z)) ->YhF2 x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhFc start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhFm bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yog bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Value Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qbwl.
Module Qbwm.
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
Import QnC QXM QgL Qbls QbfD Qblw Qblt Qblv Qbki QHA QbfW Qblx QzY QdA QFa QDp QbWT Qas QZ Qhh QT QU QbW Qan QaF Qaa QbK Qao Qbj QEK QaE QQ Qa9 Qac Qai QzQ QJ Qab QY Qnl QN Qkl Qdf QG Qay Qba QCf QB4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFo input ctxt initial k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygua s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp m v,reached Yz d Yfj z/\evaluate(Yfj,z)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiW z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Yct bs tx msg fence first z sender/\Ycj z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ YaC s ev rec/\YaC a ev rec/\ ((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yi5 pre ev) ->Yi5 a ev) /\ record_words s a rec/\YpI s a ev/\ YguY s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\ YgsM s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(Yguh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&At&Next&Flow&Run&Cm&Kind&Ca&Mark&_&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&FitA&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(Yggj a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(Ygh3 en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(YggK en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Yguj input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Site Path U P Time Floor(YjO boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(Yfq a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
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
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Ca]|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgL a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yje a en bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
split;[exact Orig|split;[exact Stack|split;[exact FitA|]]].
refine((conj Saved(conj Above(conj(conj Watch Step)_)))).
exact(Ygui input ctxt initial k sys d s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qbwm.
Module Qbwn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbls QbwM QbYa QbYc QdU Qaa Qbz QwD QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFp(s a t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YguY s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb -> (forall q,w2n rec<=w2n q ->memory t q=memory a q) ->~YhF5 s t ev.
Proof.
intros Nest X Hp Hi(Watch&_)Upper.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:forall q,Yev s ev q ->scratchStart<=w2n q ->memory t q=memory s q).
{ intros q Own Floor.
destruct(Y8Q s root stack ev rec tail l hp q Nest X Hp Hi Own Floor)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp Nest X Hp Hi q Own Floor)as(_&Hand&_&Low&_).
rewrite Upper by exact Low.
exact(proj2(proj2(proj2(Watch q Cls Away Hand Cell)))). }
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n0&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yo;lia).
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
End Qbwn.
Module Qbwo.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnC Qbls Qbwn QbwM Qfg QbWX QbwN QbnS Qbft QFa Qbbj QbmS QDp Qbm7 Qhw QbW Qc5 Qaa QbN QaG Qbz Q4y Qa3 Qio Qsf QbX QcD Qbki.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFq(start s a z t:S)ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb:Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec ->record_words s a rec ->YpI s a ev ->YguY s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb -> (forall q,w2n rec<=w2n q ->memory t q=memory a q) ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yjk t cr ev rec(n2w 2)m ->YgsM s z bs pl rows n bo arr tx log buf address msg fence first lo kb -> (forall ws item,Yaz s ws item ->Ya6 start ws ->w2n pl+64<=w2n ws ->w2n ws+40<=w2n bs ->Yr8 z t ws bs) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Keep Above Packet Upper Et Ct Link LayoutZ Band World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&Work&PL&Placed&Loc&Prefix&Sep&Rows).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaH s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ N)))as Trans.
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
assert(AboveAll:YpI s t ev).
{ intros q I;rewrite Upper by lia;exact(Above q I). }
assert(V:spill_chain t child cr((child,cr)::(ev,rec)::tail)).
{ refine(spill_child _ _ _ ev rec(n2w 2)m _ ltac:(discriminate)Link _).
apply Trans;intros q([(i&Small& ->)|Hi] &Away).
- rewrite Upper by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
exact(Keep i ltac:(lia)).
- exact(AboveAll q Hi). }
pose proof(Ymx t child cr _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((l&X) &_).
pose proof X as(_& (_&Tf&_) &_).
pose proof(proj1 Prefix)as(hp&Hp&_&Limit&_).
assert(Stable:~YhF5 s t ev).
{ exact(YhFp s a t ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb N X Hp Limit Packet Upper). }
destruct(YhF8 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|Damage].
- destruct(LayoutZ ws item labels Placed Sep Rows Prefix)as(_&End).
refine(Ygy7 s z t ws item pl bs(proj1 Prefix) (proj1 End) (Band ws item(proj1 Prefix)Work PL _)Change).
destruct Change as(w&q&Other&_&Small&Fit&_).
destruct(live_cache_unique s ws item w q(proj1 Prefix)Other)as(-> & ->);lia.
- destruct Edge as[Eq|Older].
+injection Eq as<- <-;destruct Damage as[Bad|(No&_)];[exact(Stable Bad)|exact(No A)].
+destruct Damage as[Diff|(_&No)].
*destruct(YgWl root stack ev rec tail r p N Older)as(prev&I&_).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhFB s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
*apply(No r);exists ev,rec,tail;auto.
Qed.
End Qbwo.
Module Qbwp.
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
Import QCT QXM Qbnd QwQ QHh Qblt Qbff QHj Qbwm Qbwo Qbfe QzY QbgP Qbg7 Qbg6 Qbft QdA Qb3 QDp Qbm7 Qez Qas QT Qan QaF Qaa QbK Qbj QaG QaE QQ Qa9 Qai QJ QaV Qab Qaj QY QN QG Qay Qae Qba Qar QbwK QbYa QbYc QdU Qbz QbwF QbwT QbwI QZ QCf QB4 QbwR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFr input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygua s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s -> (forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yi5 pre parent) ->Y7q t parent cont/\Y3I s t parent/\YhEs t.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X Fit.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhFo input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghC Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZA input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNV bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YgiQ input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(hp0&Hp0&_&Hi&_).
assert(FieldsSame:forall i,i<=232 ->Yl t ev i=Yl a ev i).
{ intros i Small;destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
unfold Yl;rewrite AboveChild,High;[reflexivity| |];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split.
2:{ split.
- intro Same;unfold YF in Same,Active;rewrite(f_equal snd Exit:globals t=globals final),Active in Same;injection Same as<-;lia.
- intros _ base frames older Chain.
apply(QbwR.YhFH a t ev rec older base frames Chain ActiveA(RoomA Fit)).
intros i I;apply FieldsSame;cbn[List.In]in I;intuition lia. }
assert(Mid:Y3I s a ev).
{ intros q Own FloorQ.
destruct(Y8Q s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))). }
destruct(YhFK s a ev rec tail l Fr Sep X(fun q Cls Hand Away Cell=>proj2(proj1 Commit q Cls Away Hand Cell))Mid)as((v0&Place&Slot) &_).
exists v0;split;[|rewrite FieldsSame by lia;exact Slot].
intros b c B C0;rewrite FieldsSame in B,C0 by lia;exact(Place b c B C0). }
split.
2:{ exact(YhEu entry final t child cr sp rec Gap Cap SavedMark(proj1(proj2 Record))Continuation Watch Exit). }
intros q Own FloorQ.
destruct(Y8Q s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_&Low&_).
rewrite AboveChild by lia;rewrite High by lia.
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))).
Qed.
End Qbwp.
Module Qbwq.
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
Import QI2 QbYc Qas QdU Qaa Qao QaG Qfs Qbz Qbd QwD QN QbYa Qbla QbwF QbwT QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwK QbWa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Definition YhFs(s0 t0:S) (parent cr:word 64) :=Y7q t0 parent cr/\Y3I s0 t0 parent/\(~YF t0 parent ->~YIG t0/\YhEs t0).
Lemma YhFt: ~YhFs s t ev rec ->Ygtu s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y8Q s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhFK s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell)))))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
End Qbwq.
Module Qbwr.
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
Import QCi Qao QaG Qfs Qbd QwD QbYa QdZ Q62 Qbla QW6 Qblf QblX Qblj Qy3 Q7I QI2 QbYc Qas QdU Qaa Qbz QJ Qab QN Qbwq QbwT QbwI QZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwK QbWa.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhFu(z:S): (forall q,YeR ev rec q ->(forall i,List.In i Ykh ->q<>(ev+n2w i)%w) ->Ye9 ev rec q ->cellP s ev rec q(memory s q) ->Ylr s z bs tx msg fence first ev rec q) ->YsR z t ev ->YhFs s t ev rec.
Proof.
intros Watch Tail.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(Y8Q s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFC s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhFK s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell)))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFv post last ca o:YguD s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true -> (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yj last=Yj stop ->YsR after t ev) ->YhFs s t ev rec.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhFu post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaL _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yl in*.
+rewrite<-Keep;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
End Qbwr.
Module Qbws.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc5 QB4 QXM QbgF Qbfz Qbfu QRA QbFA Qky QdU QaF FrameIterationWork QbK QaG Q49 QaM QQ Qbz Qac QJ Qab QN.
Import Qbwq QbwS QbYi Qae QbwT QbwI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhFw(s d h t:S)second r hp root stack parent cont tail l:Ygi0 bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yn s hp ->w2n hp<=scratchStart ->~YhFs s t parent cont ->Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj pre ->Yghz bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhFI s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y0w pre parent))as(K&A).
apply Lost;change(YhFs s(Yj t)parent cont);rewrite Back.
split;[exact(YhFL s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y0w pre parent))|].
split;[exact K|intro N;exact(False_rect _(N A))]. }
destruct(YRy h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target YjF[] (creation_body second)=Some(YDn second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhd _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(YAD _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End Qbws.
Module Qbwt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXM QgL Qblh Qbli Qbla QbfB QbgO QbgF QbgP Qbfu QDp Qas QdU QaF QaE QQ Qbz Qac QJ Qab QN Qblk QW6 Qa9 QG QaG QY Qbln Qay QT Qbly Qblt Qai Qan.
Import Qbwp Qbwr Qbwq Qbws QblW Qblg Qbfz QbT FrameIterationWork Qbn QbYi QaV.
Import QbwF QbwT QbwI QCf QB4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhFx(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let d:=Ybj(YaX s)pc in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ye2 bs tx msg fence first s ->Ygi0 bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->reached Yz d(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Yi5 pre parent) ->YhFs s t parent cont.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Flow Fit.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
apply NNPP;intro Lost.
pose proof(YhFt s t parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhFw bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(YguH s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Yog bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Ygub s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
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
exact(YhFv s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap Nest X Heap Hi _ last ca o Nonce Reject).
- apply Lost.
destruct Flow as[(v&Ret)|(ex&Err)].
+destruct(YhFr input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ v Ret)root stack parent cont tail l Nest X Fit)as(Place&Frozen&Mark).
split;[exact Place|].
split;[exact Frozen|intros _;split;[|exact Mark];intro Shape].
destruct(Ygtl s bs pl rows n bo arr tx log buf address msg fence first lo t input ctxt s0 k d kb h t second r lower D Site Via U P Time Floor eq_refl Layout Order Before After Mh Miss Shape(or_introl(ex_intro _ v(conj Ret eq_refl))))as(en&ca&z&last&o&m&G).
repeat match type of G with _/\ _=>destruct G as(_&G)end.
destruct G as(ex&Err&_);congruence.
+destruct(Yguk input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))as(ev&rec&Stack&_&_&_&Watch&Step).
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YF in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
exact(YhFu s t ev bs tx msg fence first root stack rec tail l heap Nest X Heap Hi t Watch(Y0w t ev)).
Qed.
End Loss.
End Qbwt.
Module Qbwu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QCi Qbcp Qblu Qbcq QFa QbwX Qbbs QN5 QbYY QBj QbF8 QdZ Qao QbE QAe QQ Qff Qac Qaq QJ QbD QCf QY QN Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yi5 x ev).
Definition YhFy:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma YhFz early second:exists k sh args suffix,creation_cut early second=Seq YhFy(DecCall k sh(strlit "stack_pop")args suffix) /\ Yjp(pair_store second 2)(effect_function(Yga1 second)5)suffix=true.
Proof. destruct early,second;do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. Qed.
Lemma YhG0(h y:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcR(creation_cut early second)h Inv site f args) ->Y6j(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yjp(pair_store second n)(effect_function(Yga1 second)5)q=true ->Yej(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YhFR o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move h(creation_cut early second) (Yga1 second) (fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold Yga1 in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfY5 in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold Yga1 in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfY5 in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Yga3 _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Yga3 _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhFz early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhFy,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YdD _(Yb3 8)YhFy ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(entry_transfer o bs tx msg fence first ev rec a P Move)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj2(proj1(proj1(proj1 Ie)))))as St.
refine(Ygue e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es Me(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywr stmt e ev rec Me Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgXG stmt e ev rec(rec+n2w i)%w _ Me Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
End Prefix.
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
Import QCi Qbl0 QbdD QTy Qyu QbWk Q7I QPb Qbcu Qbcq QFa QSu QDp Qas Qv8 Qan Qao QbE QaE QQ QN Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhG1 x z hp top:fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws&item&labels&Work&PW&Placed&Loc&Cache&Gap0&Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb Out Floor(proj1 Work)Before After Rows Cache)as(NewRows&NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&q&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
pose proof(Ydf x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.
Theorem YhG2 h early second:mapped h ->Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y6j(creation_cut early second)h(fun x=> ((Ylr s x bs tx msg fence first ev rec watch/\ Has x/\YvW s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkO bs pl rows n bo arr tx log buf msg fence first x/\Ymq s x ev msg) /\ Yae x ev/\YZ x) /\record_words s x rec).
Proof.
intros M Steps;apply(YgaG _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Yga5 early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydf x hp q H Q)as ->;exact Bound. }
destruct(Ygb1 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
exact(conj(conj(conj Wz(conj(YhG1 _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End Qbwv.
Module Qbww.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QB4 Qbwv QbdD QTy QFG QbWk Q7I QbcB QPb Qbcu Qbcq Qbfx Qbfw QdA QFa QbcX Qblc QbwY QbYd QSu QDp Qas QZ QT QU QkX Qv8 Qan Qaa Qao QbE Qah QaE Qgo Q49 QQ Qa9 QYK Qac Qai Qaq QJ Qab QCf QY QN QG Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Offset.
Context(off:N)(Small:off<=232).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhG3 input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->YkO bs pl rows n bo arr tx log buf msg fence first s ->YcC bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yl z ev off=Yl x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Yct bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Ygho h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1X s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YjF _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgZN input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhO x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yem en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygty off Small input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Offset.
Section Prefix.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem YhG4 h early second:mapped h ->Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y6j(creation_cut early second)h(fun x=> (((Ylr s x bs tx msg fence first ev rec watch/\ Has x/\YvW s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkO bs pl rows n bo arr tx log buf msg fence first x/\Ymq s x ev msg) /\ Yae x ev/\YZ x) /\record_words s x rec) /\Yi5 x ev).
Proof.
intros M Steps;apply(YgaG _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit((((W&Lx&Rest) &Bg) &Rx) &Fit)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Yga5 early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydf x hp q H Q)as ->;exact Bound. }
destruct(Ygb1 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
split;[|exact(YhFU x z ev Fr Fit(fresh_high _ _ _ _ Out))].
exact(conj(conj(conj Wz(conj(YhG1 bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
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
Import Ast HostMemory.
Import QbdE QCi QbdK QbnU QbdJ QB4 Qbwu Qbww QbeM Qblu QbdD Qfg Qyu QbWk Q7I QPb Qbcq Qbfx QdA QFa QVX Qbmv QI2 QbwY QbYd QbYe QSu QN5 QbwZ QDp QbWT QE4 Qas QZ QT Qag QkX Qaw QdZ QbW Qan QaF Qao QbE Qah QaE Qfs QbEx Qcr Q49 Qqh QdH Qml QQ Qa9 QfP Qac Qai Qaq QJ Qab Qaj QCf QY QlY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhG5 input ctxt s0 k sys d lower h pre early second ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yj h=Yj s ->evaluate(Qbcq.creation_cut early second,h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YeR ev rec watch ->Ye9 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcC bs tx msg fence first s ev ->Yi5 pre ev.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygb6 s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor YgbV YgbX).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yai _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yai _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb6;rewrite A,B;exact Scratch.
}
pose proof(YhG4 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymq s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0u start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
refine(proj2(YhG0 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre early second Mh _ Pair _ Run)).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjO start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->Yi5 z ev -> (((Ylr s z bs tx msg fence first ev rec a/\Extra z) /\Yae z ev/\YZ z) /\record_words s z rec) /\Yi5 z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgX YNs _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeZ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YgeD s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Yghp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yrd s x z rec Rx W)| |].
2:{ apply(Y1A x z ev Fit);intros off Bound.
exact(proj2(proj2(YhG3 off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body))). }
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgX YjF _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhFV start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhFX start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yrd s x z rec Rx(Y6w start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YY3 start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6i _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qbwx.
Module Qbwy.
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
Import Qnd Qbrx Qbrn Qbsj QnK QbWX Qep QPb QzT Qbti QbuF Qbfu QDp QcI Qas QT Qan FrameIterationWork Qa4 QaG Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qac Qai QJ Qab QY QN QG Qay Qar.
Import Qbup Qbuq Qbfz QbWT Qyp Qbu3 QXM Qbuo Qfo QmI Qem Qbur QbwK QbWa Qbvq Qbvp QbbM Qbz QAt QdU Qbwc Qbwk Qbwl Qbwt Qa3 Qbwx QB4 Qbbr Qbcq QI2 QCi Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhG6 lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbq.driver_prefix head x ->Yan Yar x=true ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Ye2 bs tx msg fence first x ->YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->Yln x ->Ysx x ->YV2(dec_clock x)y ->YhF2 x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch.
refine(YhFn start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
destruct Pc as(pc& ->).
assert(Cre:exists second,Yax(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Kind as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Yog bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YjO _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygi1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YF in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(Ymx x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(Ygk x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
refine(YhFx bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow _).
intros pre Exec.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YkM(dec_clock x)ev rec 112 Fr Gap(proj1 Xt)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(change(YF x child)in E';unfold YF in E';rewrite E in E';now injection E').
subst child.
exact(YhG5(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys _ lower h pre false second ev rec kb(ev+n2w 112)%w D Sys(reached_trans _ _ _ _ _ _ Iter Site)Hit U P Time ltac:(lia)Order H Exec Before After Buffer Arena Fr Gap(proj1 Xt)Cls Hand Cell TickLayout(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj(proj2(proj1(proj2 Gx))) (proj1(proj2 TickRead)))) (proj1 TickRead ev E)).
Qed.
End Cleanup.
End Qbwy.
Module Qbwz.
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
Import QN Qao Qb0 Qos.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaK Qb8t QZ QDY QnO Qbu Qae Qau Qjl QbrZ Qui Qb0 Qaa QbW QaG QdH.
Lemma head_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YuC bs pl rows n bo arr tx log builder msg fence first s ->YLD s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L)).
destruct(YV8 s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma YhG7 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:YuC bs pl rows n bo arr tx log builder msg fence first s ->YF s ev ->exists a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(_&child&rec&a&b&_&_&_& (E&_) &L)Act.
unfold YF in*;rewrite Act in E;injection E as<-;now exists a,b.
Qed.
Lemma guard_reads {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec:YuC bs pl rows n bo arr tx log builder msg fence first s ->YF s ev ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YaC t ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall q,w2n rec<=w2n q ->memory t q=memory s q) ->YbG t msg ->YrV s t bs tx msg ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros R E Tables St Fr Low Gap High Order Re.
destruct(Re(head_reads s bs pl rows n bo arr tx log builder msg fence first R))as(Reads&Keep).
refine(Yh5O t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap(proj1 St)_).
destruct(YhG7 s bs pl rows n bo arr tx log builder msg fence first ev R E)as(a&b&_&_&A&B).
assert(H:forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i).
{ intros i I;apply High;destruct Fr as(L&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybh;unfold Y8 in*;unfold Yl in H,Keep;split;rewrite H,Keep by auto;assumption.
Qed.
End Qbwz.
Module Qbx0.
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
Import Qbwz Qjl Qas QZ Qao QaG Qo5 QdH QjZ Qlb QeY Qcn Qab QN Qds Qbs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(YuC(F:=F)bs pl rows n bo arr tx log builder msg fence first).
  Definition YhG8(s:S)ev:Prop:=Ye0 s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma YhG9(s:S)ev:RH s ->YF s ev ->YhG8 s ev.
Proof.
intros R A;exact(conj(proj1 R)(YhG7 s bs pl rows n bo arr tx log builder msg fence first ev R A)).
Qed.
Lemma YhGA(s:S)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->YhG8 s ev ->RH s.
Proof.
intros Fr L Gap St(Ix&a&b&Link).
split;[exact Ix|exists ev,rec,a,b;exact(conj Fr(conj L(conj Gap(conj St Link))))].
Qed.
Lemma YhGB(s t:S)ev:YhG8 s ev -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall q,w2n q+8<=scratchStart ->memory t q=memory s q) -> (forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i) ->YhG8 t ev.
Proof.
intros(Ix&a&b&L)K D B W H.
split;[exact(YUp s t _ _ _ _ _ _ _ _ _ _ _ _ Ix K D B W)|].
exists a,b;exact(YzV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K D B W H).
Qed.
Lemma YhGC(s t:S)ev:Yj t=Yj s ->YhG8 s ev ->YhG8 t ev.
Proof.
intros E R;refine(YhGB s t ev R _(f_equal memaddrs E)(f_equal be E)_ _).
- intros;now rewrite(f_equal globals E:globals t=globals s).
- intros;now rewrite(f_equal memory E:memory t=memory s).
- intros;unfold Yl;now rewrite(f_equal memory E:memory t=memory s).
Qed.
Lemma YhGD(s t:S)ev hp top:YhG8 s ev ->table_heap_frame s t hp top -> (forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i) ->YhG8 t ev.
Proof.
intros(Ix&a&b&Tables& (floor&Rows) &Links) [H P Al Span BG TG D B W]Slots.
pose proof(YfZB s t bs pl rows n bo arr tx log builder msg fence first hp top Ix H P Al Span BG TG D B(fun q _=>W q))as New.
destruct(YfZC s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp Tables H Rows Links D B(fun q _=>W q)Slots)as(R&L).
split;[exact New|exists a,b;exact(conj(proj1(proj1 New))(conj(ex_intro _ hp R)L))].
Qed.
End ReturnReads.
End Qbx0.
Module Qbx1.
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
Import Qjl Qbx0 Qb2 QZ Qgj Qag Qf6 Qhy Qaa QbK QaG QQ Qb5 QsB QN QfN QaA Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhGE(s t:S)p bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ycr t ->evaluate(YxM,s)=(None,t) ->YF s p ->YhG8 bs pl rows n bo arr tx log builder msg fence first s p ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Ms Stack Run P RR.
pose proof Stack as St.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct St as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
change(YF s ev)in A;unfold YF in A,P;rewrite P in A;injection A as<-.
destruct Stack as(v&b0&_&_&_&Av&Cr&More).
unfold YF in Av;rewrite Ev in Av;injection Av as<-.
rewrite Cur in Cr;injection Cr as<-.
destruct(YoY en u p rec err rv[]eq_refl Ms E P C Fr Gap eq_refl Body)as(_&High).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(YhGA _ _ _ _ _ _ _ _ _ _ _ _ _ p rec Fr Lo Gap(conj Ev(conj Cur More))_).
refine(YhGB _ _ _ _ _ _ _ _ _ _ _ _ s(set_locals(locals s)u)p RR _ D Byte(fun a B=>Words a ltac:(lia))_).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];cbn;tauto.
- intros j J;unfold Yl;apply High;split.
+intros i I Eq;apply YdC in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbx1.
Module Qbx2.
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
Import QbsC QbY1 QnK QzT Qjl Qui Qbx1 Qbx0 QXd QcI Qas Qgj Qe0 Qcu QfK QlE Qcp FrameIterationWork Qa4 QaG QaE QaR QQ Qbz Qb5 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhGF(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->YbZ start y ->Yh6f head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhG8 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z p) ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpB x mid en(Ynr x mid Eq) (YpB mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0H start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(St:Ycr y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Rz.
destruct Suffix as[EndZ|(h&u&H&Catch&U)].
- destruct St as(v&b&Fr&Lo&Gap&Stack).
pose proof(proj1 Stack)as Act;unfold YF in Act.
rewrite(f_equal globals EndZ:globals y=globals z),(proj1 Exit)in Act;injection Act as<-.
exact(YhGA _ _ _ _ _ _ _ _ _ _ _ _ y p b Fr Lo Gap Stack(YhGC _ _ _ _ _ _ _ _ _ _ _ _ z y p EndZ Rz)).
- assert(Su:Ycr u)by(change(Ycr(Yj u));now rewrite<-U).
refine(Y4x _ _ _ _ _ _ _ _ _ _ _ _ u y U _).
refine(YhGE h u p _ _ _ _ _ _ _ _ _ _ _ _ _ Su Catch _(YhGC _ _ _ _ _ _ _ _ _ _ _ _ z h p H Rz)).
+change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Call Me).
+unfold YF;rewrite(f_equal globals H:globals h=globals z);exact(proj1 Exit). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbx2.
Module Qbx3.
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
Import Qjl Qbx0 Qas QZ Qab QN Qds Qbs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(YuC(F:=F)bs pl rows n bo arr tx log builder msg fence first).
Definition YhGG(i:N):=(i=168 \/i=176) \/ (i=24 \/i=40).
Definition YhGH(base s:S)ev:Prop:=YhG8 bs pl rows n bo arr tx log builder msg fence first s ev/\ forall i,i=24 \/i=40 ->Yl s ev i=Yl base ev i.
Lemma YhGI base(s t:S)ev:Yj t=Yj s ->YhGH base s ev ->YhGH base t ev.
Proof.
intros E(R&Buf);split;[exact(YhGC _ _ _ _ _ _ _ _ _ _ _ _ s t ev E R)|].
intros i I;exact(eq_trans(f_equal(fun x:S=>Yl x ev i)E)(Buf i I)).
Qed.
Lemma YhGJ base(s t:S)ev:YhGH base s ev -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall q,w2n q+8<=scratchStart ->memory t q=memory s q) -> (forall i,YhGG i ->Yl t ev i=Yl s ev i) ->YhGH base t ev.
Proof.
intros(R&Buf)K D B W H;split.
- exact(YhGB _ _ _ _ _ _ _ _ _ _ _ _ s t ev R K D B W(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
Lemma YhGK base(s t:S)ev hp top:YhGH base s ev ->table_heap_frame s t hp top -> (forall i,YhGG i ->Yl t ev i=Yl s ev i) ->YhGH base t ev.
Proof.
intros(R&Buf)Fm H;split.
- exact(YhGD _ _ _ _ _ _ _ _ _ _ _ _ s t ev hp top R Fm(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
End ReturnReads.
End Qbx3.
Module Qbx4.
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
Import QeU QgP QZ QT QBm QT8 Qao Qake QmY Qty QaG QqO QaU QaY QQ QUm QzF QadF Qej QSy QtH Qcn QJ QbEA QmL QN Qad Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhGL(ev a:word 64):=exists j,YhGG j/\ a=(ev+n2w j)%w.
Lemma YhGM ev a:YH ev ->YhGL ev a ->w2n ev<=w2n a/\(forall i,i<=232 ->~YhGG i ->a<>(ev+n2w i)%w).
Proof.
intros Fr(j&J& ->);unfold YhGG in*;split.
- rewrite frame_offset by(first[exact Fr|lia]);lia.
- intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite !frame_offset in Eq by(first[exact Fr|lia]);lia.
Qed.
Lemma YhGN {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yg8 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,YhGL ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YhGM ev a Fr Watch)as(Above&Off).
assert(Free:YdBi ev a)by(intros i I;apply Off;unfold YhGG;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBn s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbV5 s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhGO {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,YhGL ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhGN en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhGN en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YhGP {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpF,s)=(None,t) ->forall a,YhGL ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRh s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YhGM ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;unfold YhGG;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUH s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
End Qbx4.
Module Qbx5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbx4 Qas QZ QBm Qa2 QT8 Q7t QC5 Qyh Qao Qake QqO Qbn QQ QUm QzF Qjh QuO QSy QbEA QN QLm QR7 Qad Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnResultReads.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(YhGH(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhGQ(s t:state 64 F)ev rec:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpF,s)=(None,t) ->RR s ev ->RR t ev.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfRh s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YhGK _ _ _ _ _ _ _ _ _ _ _ _ base0 s t ev hp top Ls _ _).
2:{ intros i I;apply(YhGP s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero Run);exists i;auto. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yq3;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUH s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YhGR(s t:state 64 F)p ev rec r: (p=YBc \/p=YuW) ->mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->RR s ev ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->RR t ev.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YhGQ s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAl p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(YhGJ _ _ _ _ _ _ _ _ _ _ _ _ base0 u t ev GU _ D B Low _).
- intros k I;refine(YbN k _(YbK k 8)(YAl p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros i I;destruct Q as[->| ->];eapply(YhGO u t _ ev rec r Mu Fr(proj1 Iu)Push Flow);exists i;auto.
Qed.
End ReturnResultReads.
End Qbx5.
Module Qbx6.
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
Import Qbm5 QbWX QzT QbRb Qui QbmJ Qbx0 Qbx5 Q97 QIr Qb2 Qas QZ Qa2 QbAW QbAT QU QDE QD7 Q8K QbAA QC5 Qyh Qc5 Qaa QfC QbN QaG QbE QqO QaE QUD QQ QLb QP8 QzF QuO Q3Z QRo QbAN QwD QbAM QgC Qaz QX4 Qab QsB Qbu Q4E QeC QN Qds Qap QdS QUX Qba Qad Qos Qb0 Qao Q9e Qmo Qbx3 Q8T.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhGS(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Ykj,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YhGH bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygvg s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
refine(YhGR _ _ _ _ _ _ _ _ _ _ _ _ s c v YBc parent previous o(or_introl eq_refl)Mc Fr Ic FC _ Tail Flow).
pose proof(YI _ _ _ _ Roll Mu)as Ma.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
pose proof(YhG9 _ _ _ _ _ _ _ _ _ _ _ _ a parent(conj(proj1 Ja)(proj1(proj2 Ja))) (proj1(proj1 Ia)))as Ra.
pose proof(YNF a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ra0:YhGH bs pl rows n bo arr tx log builder msg fence first s a parent).
{ split;[exact Ra|intros j J;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia]. }
refine(YhGJ _ _ _ _ _ _ _ _ _ _ _ _ s a c parent Ra0 _ D B _ _).
+intros key I;refine(YbN key _(YbK key 8)YoR _ a c _(proj1 Ma)Account).
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros q H;apply Keep;intros i I Eq;subst q;cbn in I;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J;unfold YhGG in J;apply Keep;intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhGT(s u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybh s parent msg ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,c) ->Yex c parent previous bs pl rows n bo arr tx log builder msg fence first ->YhGH bs pl rows n bo arr tx log builder msg fence first s c parent.
Proof.
intros builder Joint Fr Parent Mu Above Ch Iu View Cu Pu Logs Fu Succ Ic.
destruct(Yf6R s u parent previous bs pl rows n bo arr tx log builder msg fence first Joint Fr Parent Iu View)as(a&b&LinkU).
assert(Site:QbAM.Yf73 u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yfz2 u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
split.
2:{ destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf74 u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
intros i I;rewrite Fields by(unfold YBp;cbn;intuition congruence).
injection View as Mem Dom Be;unfold Yl;now rewrite Mem. }
split;[exact(proj2 Ic)|exists a,b].
assert(Extra:YvD u(Yf75 parent)).
{ destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_).
pose proof Pu as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
pose proof(Yf8F u parent previous(Yfi u parent previous Pu))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yl in Htab;now rewrite Htab).
assert(D0:QbAW.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf87 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 Iu))Ptr Limit).
destruct(Yf88 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQd u parent child Mu(proj1(proj1 Iu))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo addr A.
exact(YfGj u bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]parent previous hp old fresh warm Cu(or_introl eq_refl)L tab Htab keys nodes ord cap size stride R ns Ns Lo addr A). }
intros en dst src At D S;right;right;right.
destruct(Yf7y u en parent dst(proj1 Mu)(proj1(proj1 Iu))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7t u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(top2&Ptr' &Lo&Hi).
assert(Re:Ynq en tab kk nn oo cc sz st).
{ refine(YVc u en tab kk nn oo cc sz st Ready(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists top2;split;[exact Ptr'|lia].
- intros addr A;rewrite Mem2;exact(Keep addr A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros addr A;pose proof(Yf76 parent addr Fr A).
split;[change(w2n Yy)with scratchStart;lia|unfold YFd,YtG;lia]. }
exact(Yf79 u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ a b Mu Fr Above Ch Iu LinkU Site Extra Succ).
Qed.
Theorem YhGU(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkR x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8O bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Ykj \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YhGH bs pl rows n bo arr tx log builder msg fence first s v parent.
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygvf start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhGS s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(Ygvh head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhGR _ _ _ _ _ _ _ _ _ _ _ _ s c v YuW parent previous o(or_intror eq_refl)Mc Fr Ic FC _ Tail Flow).
exact(YhGT s u c child parent previous Joint Fr Parent Mu Above Ch Iu View Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Ic).
Qed.
End Return.
End Qbx6.
Module Qbx7.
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
Import QZ Qta QU QXw QsL QK6 QuO QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YhGV root(start s t:S)child empty o:reached root start Yeo s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YjG,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->let x:=set_var(strlit "empty")(ValWord empty)s in exists p v,Ya x(strlit "child")child/\ ((Yl s child 160<>panSem.Word(n2w 0) /\p=Ykj) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAx)) /\ reached root start p x/\evaluate(p,x)=(o,v) /\Yj t=Yj v.
Proof.
intros At Kind Child Empty Body GoodFlow x.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as D.
assert(G:eval s YVg=Some(ValWord(n2w 1)))by(unfold YVg;cbn[eval];rewrite Kind;reflexivity).
assert(Enter:reached root start YbOI s)by(exact(reached_child _ _ _ _ _ _ D(branch_run _ _ _ s _ G))).
let other:=eval cbv delta[YjG Yeo]iota beta zeta in(match YjG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YVg YbOI other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOI,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))YbOJ s(ValWord empty)Empty eq_refl))as ChoiceAt.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOJ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlD 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlD 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlD 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YmF _ _ _ _(QU.Ybg x _ _(n2w 160)Cx)E)as Cell.
rewrite(proj2 create_choice_shape)in ChoiceAt.
destruct(classic(err=n2w 0))as[->|NZ].
- assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice.
exists YAx,v;refine(conj Cx(conj(or_intror(conj Cell eq_refl))(conj _(conj Choice eq_refl)))).
exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
- assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
exists Ykj,v;refine(conj Cx(conj(or_introl(conj _ eq_refl))(conj _(conj Choice eq_refl)))).
+intro Z;assert(Z0:Yl s child 160=panSem.Word err)by exact Cell;congruence.
+exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
Qed.
End Qbx7.
Module Qbx8.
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
Import Qbx7 Qbx0 Qas QZ QBm Qag Qa2 QU QXw Qck Qcu QsL Qyh Qaa Qao Qb9 QbA QaG QK6 QQ QuO QJ Qab QN Qds QcG Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(YhGH(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example release_keys:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)YmU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_dispatch_reads(en s last:S)result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcu.finish_body en Yeo s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=Ykj) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAx)) ->reached Qcu.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGV Qcu.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as O.
pose proof(YhGI _ _ _ _ _ _ _ _ _ _ _ _ base0 v t parent Frame O)as R.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact R].
pose proof Fr as(Pf&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
assert(Keep:forall q,w2n q<>w2n parent ->memory last q=memory t q).
{ intros q Off.
refine(YhE YjE t q(proj1 Mt)_(YjE,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxd as(Calls&Glob&Checked).
apply(YCY _ _ _ _ _ _(proj1 Mt)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Checked).
intros i[<-|[]]Eq.
rewrite Eq,(proj1 WORD_ADD_0)in Off;lia. }
destruct(evaluate_invariants _ _ _ _ Release)as(D&_&B&_).
refine(YhGJ _ _ _ _ _ _ _ _ _ _ _ _ base0 t last parent R _ D B _ _).
- intros k I;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_keys _ I)t last _(proj1 Mt)Release).
- intros;apply Keep;lia.
- intros i I;unfold YhGG in I;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End Qbx8.
Module Qbx9.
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
Import Qbgi QbsS Qbgc QbQu Q63 Qui Qbx6 Qbx8 Qbx0 Q9e Qbis QXd Qas QZ Qaa QaG QbE QqO Qos QQ QLb QP8 Qcn Qab QaQ QN QdS Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhGW(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yl3 s parent prev ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7J head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygka s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMZ child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz1 s en bs tx msg Frame)Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfk bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkd s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkd s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
refine(YhGI _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
enough(Lost:YhGH bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
exact(YhGS bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok).
Qed.
End Qbx9.
Module QbxA.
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
Import QzT QbRb Qbiw Q97 Qb2 Qas QZ QU Qc5 QfC QaG QbE QqO QQ QLb QP8 QzF QuO QX4 Qab QsB Qbu QeC QN QSd Qds QdS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhGX {F}(head s u v:state 64 F)child rec parent previous kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yg8O bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Ykj \/p=YlU) ->evaluate(p,u)=(None,v) ->YxU v scratchStart(w2n previous).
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
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
exact(Ygpb head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf).
Qed.
End QbxA.
Module QbxB.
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
Import Qas QZ Qa2 Qyh Qaa Qao Qb9 QbA QaG QQ QJ QN QSd Qds Qcs Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnCopy.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(YhGH(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)YmU=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)YmU=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGY(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Ytj,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->RR x ev ->RR t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhGJ _ _ _ _ _ _ _ _ _ _ _ _ base0 x t ev Gi _(eq_trans Dom Dx) (eq_trans Be Bx)_ _).
- intros k I;rewrite Keys by exact I.
exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros i I;unfold YhGG in I;unfold Yl;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
End ReturnCopy.
End QbxB.
Module QbxC.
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
Import QbxB Qbx0 Qas QBm Qag QU Qck Qcu QsL Qyh Qmo Qao QaG QK6 QQ QzF QuO QJ QN QBx QSd QcG Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(YhGH(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhGZ(en s last:S)result parent prev kind:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcu.finish_body en Yeo s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) -> (forall p v,(p=Ykj \/p=YlU) ->evaluate(p,s)=(None,v) ->YxU v scratchStart(w2n prev)) -> (forall p v o,(p=Ykj \/p=YlU) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Ykj \/p=YlU) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Ykj;now split;[left|].
- exists YlU;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YhGY _ _ _ _ _ _ _ _ _ _ _ _ base0 u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(Account p u None Which Arm(or_introl eq_refl))).
Qed.
End Reads.
End QbxC.
Module QbxD.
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
Import Qbm5 QbxA QzT QbRb Qui Qbx6 QbxC Qbx0 QXd Qas Qcu QaE QQ QbRf QN Qbx3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhGa(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YsA x en child rec parent prev kind message rest ->YkR x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8O bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z parent.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(YhGI _ _ _ _ _ _ _ _ _ _ _ _ en last z parent(eq_sym End)_).
refine(YhGZ _ _ _ _ _ _ _ _ _ _ _ _ en en u last result parent prev kind Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhGX head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhGU bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
Qed.
End Return.
End QbxD.
Module QbxE.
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
Import Qbc7 Qbx4 Qbx0 Qas QZ Qaa Qao QaG QqO Qbn QQ Qcn QN QLm Qbc6 Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhGb(base0 s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YhGH bs pl rows n bo arr tx log builder msg fence first base0 s ev ->YhGH bs pl rows n bo arr tx log builder msg fence first base0 t ev.
Proof.
intros builder M Fr Ix Run Flow R.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
refine(YhGI _ _ _ _ _ _ _ _ _ _ _ _ base0 z t ev End _).
refine(YhGJ _ _ _ _ _ _ _ _ _ _ _ _ base0 s z ev R _(eq_trans D Dx) (eq_trans B Bx)W _).
- intros k I;rewrite<-G;apply Keys;apply List.in_or_app;right;apply List.in_or_app;now left.
- intros i I;unfold Yl;rewrite(YhGO x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow _(ex_intro _ i(conj I eq_refl))).
unfold YhGG in I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by lia;lia.
Qed.
End QbxE.
Module QbxF.
Import QcY Qd1.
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
Import QtN Qbj2 Qbgi Qbwz QnK Qbsc QzT Qbgc QbQu QdA Q63 QJD Qbx6 QbxE Qbx8 Qbgb Q9e Qbis QXd QbOU Q97 Qb2 Qas Qb0 QZ QT QBm QC5 Qcu Qmo Qan Qaa QaG QqO QaE QQ QLb QP8 Qa9 Qai QJ Qab QaS QsB Qbu QaQ QN Qds QG Qbc6 Qd3 Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhGc input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh7Y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
refine(YhGI _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygjz s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygpi s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yfz3 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Pm:Ybh mid parent msg).
{ pose proof(proj2(Replay(head_reads s bs pl rows n bo arr tx log builder msg fence first(conj(proj1 Joint)(proj1(proj2 Joint))))))as Keep.
unfold Ybh,Y8 in Parent|- *;unfold Yl in Keep,Slot;rewrite !Slot,!Keep by(auto;lia);exact Parent. }
pose proof(Y9B x child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Cx(or_introl eq_refl)Px Mx Fr Above Name Ix Own Fl)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mx)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head x c child parent prev bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Above Name Ix Pl Bo Gx Sites Succ)as(_&Ic&Fields).
enough(Lost:YhGH bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
refine(YhGb mid c y parent prev o bs pl rows n bo arr tx log buf msg fence first(YI _ _ _ _ Succ Mx)Fr Ic Tail Ok _).
refine(YhGT bs pl rows n bo arr tx log buf msg fence first mid x c child parent prev Jm Fr Pm Mx Above Name Ix _ Cx Px Own Fl Succ Ic).
now rewrite MemX,Dom,Byte.
Qed.
End QbxF.
Module QbxG.
Import QcY Qd1.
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
Import QLN Qbm5 Qbgi QbsG QnK QbsS QzT Qbgc QdA Qb3 Qui Qbx9 QbxD QbxF Q9e QXd QcI Qas QZ QT Qcu Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qd3 Qad Qbx3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhGd input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghT bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhGc input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhGe input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcC bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhGa bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhGd input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6s start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhGW before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh7K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QbxG.
Module QbxH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL Qvy QcI Qgz Qhw QbN QaG Qbd Qbu QN Qa3 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YhGf(start s y:S)child rec parent prev rest:YbZ start s ->YVa start y ->YaH s child rec((parent,prev)::rest) ->YF y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->Yei s y parent prev -> (exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n(Y8(memory s)rec 56)<=w2n fp) -> (forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YbZ start y.
Proof.
intros(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&_&PBuf) (p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1) (E&R&Chain)A Cur Obs(fp&Fp&Upper)Keep.
unfold YF in Ec,E,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YF in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind msg xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
destruct(YqG _ _ _ _ _ NP)as(Links&_).
pose proof(Yqt s y parent prev _ _ SpP Links Obs)as Sy.
pose proof(Ymx _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists parent,prev,rest,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1 _))))).
destruct(YfzD _ _ _ _ _ _ _ PBuf)as(Lo&Len&Fit&_&Tail).
split.
- exists fp;split;[exact Fp|].
assert(H:forall i,i=24 \/i=32 \/i=40 ->Y8(memory y)parent i=Y8(memory s)parent i).
{ intros i I;unfold Y8;now rewrite Keep. }
rewrite !H by tauto;lia.
- exists fp;split;[exact Fp|].
eapply YfzB;[|exact Upper].
eapply YfzC;[|exact Tail].
intros a I;apply Obs;exact(YfzI _ _ _ _ _ _ NP I).
Qed.
End QbxH.
Module QbxI.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc5 QsL QE6 QjD Qsy Qtb QbA Qcs QJ Qcu QadW Qck Qag.
Lemma YhGg {F} root(start:state 64 F)key sh e q(s t:state 64 F)tag exn:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception tag exn),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(Exception tag exn),u) /\globals t=globals u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YhGh {F} name key tail(s t:state 64 F)w tag exn:Ya s key w ->evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(Exception tag exn),t) ->evaluate(tail,set_global name(ValWord w)s)=(Some(Exception tag exn),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Example creation_prefix_keeps_cont:keeps_key(strlit "cur_cont")Ynj YcE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGi {F}(s t:state 64 F)kind:Ya s(strlit "kind")kind ->kind<>n2w 2 ->evaluate(YcE,s)=(None,t) ->t=s.
Proof.
intros K NZ E;unfold YcE in E;cbn[drop_declarations Yh guestFn_finish_child body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Off:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Off in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Theorem YhGj {F} (s t:state 64 F)child rec parent previous kind msg tag exn:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous kind msg -> (kind=n2w 2 ->forall en:state 64 F,reached finish_body s YcE en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->Yft YcE en(rec+n2w 8)%w) ->evaluate(Yh guestFn_finish_child,s)=(Some(Exception tag exn),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) \/FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YhGg _ _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YhGg _ _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YhGg _ _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YhGg _ _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YhGg _ _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcE in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcE,entry))as[r mid]eqn:Pre in Body';destruct r as[v|].
{ injection Body' as ->End;left.
assert(G:globals t=globals mid)by congruence;rewrite G,(Yap _ _(proj2 active_writer_table)(YcE,entry)Code creation_prefix_keeps_cont _ _ Pre);exact Rec. }
right.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymy(strlit "rec")YcE eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymy(strlit "parent")YcE eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yl mid rec 8=panSem.Word previous).
{ destruct(decide(kind=n2w 2))as[Create|Ord];[|rewrite(YhGi entry mid kind K Ord Pre);exact Prev].
unfold Yl;rewrite(YhE YcE entry(rec+n2w 8)%w Code(ParentSlot Create entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (YcE,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YhGh _ _ _ mid _ _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YFJ pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6i st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbxI.
Module QbxJ.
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
Import QPP QsL Qao SiteTracker QbQz QJ QQ QT QN QY QzF Qag ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaH Qah Qbq Qcu QG Qa4 QaR QaP FrameIterationWork.
Import QTK Qae Q4t QjD Qab.
Import lemmas.
    Import Qaw Qo6 QcQ Qav Qag.
  Lemma YhGk {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(YcE,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "frame_mem_ptr")=FLOOKUP(globals sn)(strlit "frame_mem_ptr").
Proof. intros C E;refine(Yap _ Yg6G _(YcE,sn)C _ r mid E);vm_compute;reflexivity. Qed.
Lemma YhGl {F}(sn mid:state 64 F)cap:code sn=Yi ->Yeq cap(globals sn) ->evaluate(YcE,sn)=(None,mid) ->Yeq cap(globals mid).
Proof.
intros C O E;refine(Y1a YcE sn mid cap None C _ _ _ O E Logic.I);[vm_compute;reflexivity|vm_compute;reflexivity|].
intros k I;revert k I;apply(forallb_forall(fun k=>keeps_key k(fun _=>true)YcE));vm_compute;reflexivity.
Qed.
  Import Qh8.
    Import QRt QkC QlJ QfT QcT.
  Definition YhGm(p:prog 64):=match p with|Seq(Assign Global k(Var Local x))_=>bool_decide(k=strlit "ev") &&bool_decide(x=strlit "parent") |_=>false end.
Example creation_rest_heap_checks:forallb(YaF YhGm QkC.writer_family)(functions guestAst)=true/\ forallb(YaF YhGm YjX)(functions guestAst)=true/\ excludes_site YhGm YjX YgB=true/\ YhGm QG.entry_call=false/\YhGm(Seq YgB YoO)=false/\ YhGm YNy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhGn input ctxt s0 k fin sn mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcu.finish_body fin ->lreach(Yh guestFn_finish_child)fin YcE sn ->evaluate(YcE,sn)=(None,mid) ->exists hp,Yn mid hp/\w2n hp<=scratchStart.
Proof.
intros D start Hit Lsn Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct creation_rest_heap_checks as(Writers&Init&First&Entry&Main&Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _(YfsR fin sn mid Lsn Run)))as At.
destruct(Ydb2 start mid YhGm YNy M(Yac _ _ _ D)Writers Init Entry Main First Obs At)as(hp&H&_&Bound&_).
exists hp;exact(conj H Bound).
Qed.
  Import Qb5g Q2I QQ2 Qb9.
Lemma YhGo f:YA8 f=finish_stack ->f=strlit "stack_push".
Proof.
unfold YA8;destruct(YetK f);[discriminate|];destruct(YdB YetH f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "memcpy"));[discriminate|];destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhGp f:YA8 f=finish_copy ->f=strlit "memcpy".
Proof.
unfold YA8;destruct(YetK f);[discriminate|];destruct(YdB YetH f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|].
destruct(bool_decide(f=strlit "memcpy"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhGq f:YA8 f=finish_exception ->f=strlit "frame_exception".
Proof.
unfold YA8;destruct(YetK f);[discriminate|];destruct(YdB YetH f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"));[discriminate|].
destruct(bool_decide(f=strlit "frame_exception"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|discriminate].
Qed.
  End QbxJ.
Module QbxK.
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
Import Qui QXd QcI Qb2 Qgj QT QBm Qag Qa2 Qf6 Qhy Qcu QbxI QBK Qyh Qaa QbK Qao QaG QbxJ QQ QCC ProtectedGlobal Qcn QJ Qab Qbu QN Qa3 QfN QaA Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation key:= (strlit "frame_mem_ptr").
Definition YhGr(p:prog 64):=forall(s t:S)ex,code s=Yi ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Lemma YhGs k sh e p:YhGr p ->YhGr(Dec k sh e p).
Proof.
intros IH s t ex C Run.
destruct(YhGg _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(x&u&_&_&Body&G).
rewrite G;exact(IH(set_var k x s)u ex C Body).
Qed.
Lemma cursor_seq p q:@ProtectedGlobal.global_frame key HostMemory.HostMemory p ->YhGr q ->YhGr(Seq p q).
Proof.
intros K IH s t ex C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:E in Run.
- injection Run as -> ->;exact(K _ _ _ C E).
- rewrite(IH u t ex(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Run);exact(K _ _ _ C E).
Qed.
Lemma YhGt:YhGr Qcu.finish_body.
Proof.
change(YhGr(Yh guestFn_finish_child));rewrite finish_body_shape.
do 11 apply YhGs.
apply cursor_seq;[exact(fun s t r C E=>YhGk s t r C E)|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq.
- refine(YbN _ _(YbK key 14)_ _);vm_compute;reflexivity.
- change(YhGr YjE);intros s t ex C Run.
exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)s t ex C Run).
Qed.
Lemma YhGu: @ProtectedGlobal.global_frame key HostMemory.HostMemory YxM.
Proof. refine(YbN _ _(YbK key 8)_ _);vm_compute;reflexivity. Qed.
Lemma YhGv {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya7 t ev rec ->evaluate(YxM,s)=(None,t) ->YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ forall i,i=24 \/i=32 \/i=40 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoY en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros j H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YhGw(start x en z y:S)child rec p r kind m tail:YbZ start x ->YsA x en child rec p r kind m tail ->YkR x en ->mapped en -> ((exists rv,evaluate(Qcu.finish_body,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z) \/exists ex h u,evaluate(Qcu.finish_body,en)=(Some(Exception(strlit "EvmErr")ex),z) /\ Yj h=Yj z/\evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->exists fp,FLOOKUP(globals y)key=Some(ValWord fp) /\w2n(Y8(memory x)rec 56)<=w2n fp.
Proof.
intros(c&rc&rest&rt&st& ((Ec&Rc&_) &_) &_&Sp&_&_&_&old&Fp&PBuf) ((E&R&Chain) &_&_&Fr&Lo&Gap&_&_&_&_&Cur&_) (High&Keys&_)M[(rv&Call&End)|(ex&h&u&Call&H&Catch&U)].
- exists(Y8(memory x)rec 56);split;[|lia].
rewrite(f_equal globals End:globals y=globals z),(proj1(Yg8F en z rec rv(proj1 M)Cur Call)).
unfold Y8;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yo by(pose proof(w2n_lt child);lia);lia.
- unfold YF in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(YfzD _ _ _ _ _ _ _ PBuf)as(_&_&_&Bound&_).
exists old;split;[|exact Bound].
assert(C:code h=Yi)by(rewrite(f_equal code H:code h=code z);exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))).
rewrite(f_equal globals U:globals y=globals u),(YhGu h u None C Catch),(f_equal globals H:globals h=globals z), (YhGt en z ex(proj1 M)Call),Keys by(cbn;tauto);exact Fp.
Qed.
End QbxK.
Module QbxL.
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
Import QkL QbsC QbY1 QnK QzT Qui QbxH QbxK Qbgb QXd QcI QZ Qgj Qe0 Qcu QfK QlE Qaa Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz Qb5 Qcn QJ Qab Qbu QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhGx(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->YVa start y ->w2n msg+176<=scratchStart ->Yh6f head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->forall i,i=24 \/i=40 ->Yl z p i=Yl en p i) ->YbZ start y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Small Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpB x mid en(Ynr x mid Eq) (YpB mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0H start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Cursor:exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n(Qbu.Y8(memory x)rec 56)<=w2n fp).
{ refine(YhGw start x en z y child rec p r kind m tail Bank Parent Protection Me _).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- left;exists rv;exact(conj Call(eq_trans End Back)).
- right;exists exn,h,u;exact(conj Call(conj H(conj Catch(eq_trans End U)))). }
assert(Return:forall result,evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->YbZ start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&Len&_).
assert(St:Ycr y).
{ pose proof Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Cells.
destruct(Ygk0 en z y p r bs tx msg fence first Small(YI _ _ _ _ Call Me)St Suffix Exit)as(((Act&Cur&Stack) &Obs&_) &_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
refine(YhGf start x y child rec p r tail Bank Next Chain Act Cur _ Cursor _).
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt p);lia)|];lia.
- intros i I;change(Yl y p i=Yl x p i).
transitivity(Yl z p i).
+destruct Suffix as[Ez|(h&u&H&Catch&U)].
*exact(f_equal(fun st:S=>Yl st p i)Ez).
*assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Call Me)).
assert(StU:Qcn.Ya7 u p r).
{ change(Qcn.Ya7(Yj u)p r);rewrite<-U;exact(conj Act(conj Cur Stack)). }
exact(eq_trans(f_equal(fun st:S=>Yl st p i)U) (eq_trans(proj2(proj2(YhGv h u p r Mh Fr Gap StU Catch))i I) (f_equal(fun st:S=>Yl st p i)H))).
+transitivity(Yl en p i).
*destruct I as[->|[->| ->]];[apply Cells;auto|exact Len|apply Cells;auto].
*apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QbxL.
Module QbxM.
Import QcY Qd1.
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
Import QLN Qbm5 Qbbo Qbju Qbsg Qbsh QnK QzT Qjl Qbfu Qui Qbx2 QbxG QcI Qas QT Qan Qcp FrameIterationWork Qa4 QaE QaR QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Import QkL QbxL Qbx3 QXd Qgj Qcu QfK QlE Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhGy input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->YVa start post ->w2n msg+176<=scratchStart ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yar post=true ->YbH(dec_clock pre)post j ->YbZ start post/\YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Next Small Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh7d input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
enough(Callbacks: (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock pre)Ybo mid ->Yj mid=Yj pre ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR pre en ->YsA pre en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhGH bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z p)).
{ assert(Y:YbZ start post).
{ refine(YhGx start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Before After Low Addr Bank Next Small Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj2(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
split;[exact Y|].
refine(YhGF start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Before After Low Addr Bank Y Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj1(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh7c bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
refine(YhGe input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX1 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QbxM.
Module QbxN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QmN Qaa Qao QfC QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Definition YQU(ev rec p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Theorem YhGz {F}(x y:state 64 F)ev rec:YH ev ->YcF y ev rec -> (forall p,YQU ev rec p ->memory y p=memory x p) -> (forall b len,YcH y ev b len ->YcH x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Kp.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Pub:Yl y ev 136=Yl x ev 136)by(apply Kp;unfold YQU;rewrite Off by lia;lia).
assert(Log:forall v d c,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w c) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yl y ev 88=Yl x ev 88)by(apply Kp;unfold YQU;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yl y l i=Yl x l i).
{ intros i I;apply Kp;unfold YQU;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl y tab i=Yl x tab i).
{ intros i Small;apply Kp;unfold YQU;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End QbxN.
Module QbxO.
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
Import QbxN Qb2 Qgj Qag Qf6 Qhy Qaa QbK Qao QaG QQ Qcn QN QfN QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhH0(ev rec p:word 64):=YQU ev rec p \/w2n p=w2n ev+8 \/w2n p=w2n ev+232.
Lemma YhH1 {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya7 t ev rec ->evaluate(YxM,s)=(None,t) ->YF s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ forall a,YhH0 ev rec a ->memory t a=memory s a.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoY en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros p H;unfold YhH0,YQU in H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
End QbxO.
Module QbxP.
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
Import Q97 QbbU QZ QU Qmo Qao QfC QqO QUD QeG QQ QX4 QeC QN QbAB QbAC QbSl QbdN QbOX QblH Qma Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhH2(u t:S)parent(hp:word 64):Prop:= (forall b len,YeO t parent b len ->YeO u parent b len \/w2n hp<=w2n b) /\ exists l,Yl u parent 88=panSem.Word l/\Yl t parent 88=panSem.Word l/\ forall top,Yn t top ->YgCj u t l(w2n hp)top.
Theorem YhH3(u t:S)cursor child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->Yfz7 u ->Yn u cursor ->YhH2 u t parent cursor ->YgtP u t bs tx msg fence first parent cursor.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run Big H(Del&l&Slot&End&Origin).
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf6W u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgWA u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
assert(cursor=hp)by(unfold Yn in H;rewrite Ptr in H;now injection H);subst cursor.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:Yg0 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YrX u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf6S u t None _ _(proj1 M)Run);cbn;auto. }
split;[exact Del|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as<-.
destruct(Origin top P data cap Data Size Small)as[(D0&C0)|(Low&Fit&Wide&Large)].
- left;auto.
- right;split;[exact Low|split;[exact Wide|]].
destruct Large as[Large|Tiny].
+exact(proj2(Ygbh u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap) (proj1 L)Post Low ltac:(lia)Fit)).
+exfalso;destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d&_&_&Q& (W&_) &_) &_).
rewrite Slot in Q;injection Q as<-.
exact(Big parent(proj1(proj1 I))l d Slot W Tiny).
Qed.
End QbxP.
Module QbxQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvp Qbfu Qgz QmN Qaa QbN QaG Qbz Qbd QAt Qcn QN Qa3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbvr Qbgb QbxO QbxN Qui QQ Qao Qad Qb5 Q4y QbxP Qab Qe0 Qgj.
Definition YhH4(s z:S)ev(hp:word 64):Prop:=forall b len,YcH z ev b len ->YcH s ev b len \/w2n hp<=w2n b.
Lemma YhH5(s z:S)ev hp last:Yn z last ->YhH2 s z ev hp ->YhH4 s z ev hp.
Proof.
intros Hp(Del&v&Pre&Post&Vec)b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec last Hp b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8.
Qed.
Lemma YhH6(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Ywj start s bs tx msg fence first ->Ywj start t bs tx msg fence first ->YaH s child top((ev,rec)::tail) ->YkR s en ->Ye2 bs tx msg fence first s ->Ysx s ->Yn s hp ->w2n msg+176<=scratchStart ->mapped z -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->YJv en z ev rec bs tx msg fence first ->YhH4 s z ev hp ->Ysx t.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR) (((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt) &_)Current(High&_)Read Old Hp Low M End Exit Origin.
pose proof(proj1 Post)as(E&R&_).
destruct(YaL _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycr t).
{ exists e,q;exact(conj Fr(conj(YcS t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
destruct(Ygk0 en z t ev rec bs tx msg fence first Low M St End Exit)as((New&Obs&_) &_).
pose proof New as(A&B&_);unfold YF in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymx s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((l&X0) &_).
refine(ordered_pop s t c r ev rec tail root stack bs tx msg fence first hp Current Nest(proj1(proj2 X0))Old Read(CR c r _ Current)Hp New _ _).
- pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
pose proof(YcS t ev rec Post).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros a(Hit&Diff);rewrite(Obs a(conj Hit Diff));apply High.
destruct Hit as[(i&I& ->)|Above];[rewrite Yo by lia|];lia.
- intros b len Alloc;apply Origin.
refine(proj1(YhGz z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya7 u ev rec)by(change(Ya7(Yj u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhH1 h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
Qed.
End QbxQ.
Module QbxR.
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
Import QYz Qbm5 QbxO QZ Qgj QfC QaG QQ Qbz Qcn Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition return_view(s:S)ev rec:Prop:=exists(z:S)l,YcF z ev rec/\Yl z ev 88=panSem.Word l/\YDQ z ev rec l/\ forall a,YhH0 ev rec a ->memory z a=memory s a.
Lemma YhH7(s t:S)ev rec: (forall a,YhH0 ev rec a ->memory t a=memory s a) ->return_view t ev rec ->return_view s ev rec.
Proof.
intros Keep(z&l&F&Slot&Bank&Words).
exists z,l;refine(conj F(conj Slot(conj Bank _)));intros a W;rewrite Words,Keep by exact W;reflexivity.
Qed.
Lemma YhH8(start y z:S)bs pl rows n bo arr tx log buf address msg fence first lo:YBM bs pl rows n bo arr tx log buf address msg fence first lo start y -> (Yj y=Yj z \/exists(h u:S),mapped h/\Yj h=Yj z/\evaluate(YxM,h)=(None,u) /\Yj y=Yj u) ->forall ev rec,YF z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros(((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YF z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\ forall a,YhH0 e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YF;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya7 u e r)by(change(Ya7(Yj u)e r);rewrite<-Y;exact St).
destruct(YhH1 h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YF;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YF in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
End QbxR.
Module QbxS.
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
Import QcD Qb4l Qfg QbWX QbSI QFj Qas QZ QbQw QmN QaG QaE QxJ QN Qat Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhH9(x y:state 64 F)ev:Prop:= (forall b len,YcH y ev b len ->YcH x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Lemma YhHA(en u:state 64 F)ev hp stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YF en ev ->YF u ev ->table_heap_frame en u hp stop -> (forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) -> (exists ws item,Yaz en ws item) ->YhH9 en u ev ->Good en ->Good u.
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
exact(Yt7 en u bs tx msg fence first owns hp stop R Step).
- intros e Ae;rewrite(Id e Ae).
destruct(YMR en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y6g u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+exact(YxE en u hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Step J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(w&q&b&len&c&k&Cache&Hit&Rest).
assert(New:Yaz u ws item).
{ destruct Old as(h&H&Al&Max&Low&R).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj Low _)))).
refine(YiZ en u _ stop ws item R(proj1 Span)_ D B0 _).
- apply Keep;now left.
- intros b0 n0 p Seg Fit;apply Words.
pose proof(YlJ en _ ws item Low R b0 n0 Seg)as(_&_&End).
unfold YC in Fit;lia. }
destruct(live_cache_unique u ws item w q New Cache)as(-> & ->).
apply(Clear ev A);exists ws,item,b,len,c,k;exact(conj Old(conj(Alloc b len Hit)Rest)).
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End QbxS.
Module QbxT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbxN QbxS QZ Qaa Qao QfC QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Definition YhHB(ev rec l p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n l+24/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Lemma YhHC {F}(x y z:state 64 F)ev rec l:YH ev ->YcF z ev rec ->Yl z ev 88=panSem.Word l -> (forall p,YQU ev rec p ->memory z p=memory y p) -> (forall p,YhHB ev rec l p ->memory y p=memory x p) ->YhH9 x y ev.
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (v0&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Slot0 Post Kp.
rewrite Slot0 in Read;injection Read as<-.
specialize(Head l Slot0).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Read:Yl y ev 88=panSem.Word l).
{ unfold Yl;rewrite<-Post by(unfold YQU;rewrite Off by lia;lia);exact Slot0. }
assert(InitY:Yl y ev 136=panSem.Word tab).
{ unfold Yl;rewrite<-Post by(unfold YQU;rewrite Off by lia;lia);exact Init. }
assert(Pub:Yl y ev 136=Yl x ev 136)by(apply Kp;unfold YhHB;rewrite Off by lia;lia).
assert(Log:forall v d c,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w c) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yl y ev 88=Yl x ev 88)by(apply Kp;unfold YhHB;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yl y l i=Yl x l i).
{ intros i I;apply Kp;unfold YhHB;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite InitY in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl y tab i=Yl x tab i).
{ intros i Small;apply Kp;unfold YhHB;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End QbxT.
Module QbxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbSl QaMb QZ QT Qag QU Qck Qmo Qao QaG QaP QdO QQ Q0Z QB6 Qac Qaf QbAE QJ QbD Qab Qaj QlW Qnc QaMU QN QaT Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YhHD {F}(start s t:state 64 F)parent hp l(P:footprint):mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydm start Yoc s ->Yjl s parent P ->Yl s parent 88=panSem.Word l ->evaluate(Yoc,s)=(None,t) ->forall stop,Yn t stop ->YgCj s t l(w2n hp)stop.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Slot Run.
set(I:=fun u:state 64 F=>Yjl u parent P/\Yl u parent 88=panSem.Word l/\ forall h,Yn u h ->YgCj s u l(w2n hp)h).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&L&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem.
split;[exact(Yf6d x y parent P Mem Owned)|split;[unfold Yl;now rewrite Mem|]].
intros h H;unfold Yn in H;rewrite(f_equal snd Data:globals y=globals x)in H.
apply(YgCl s x y l _ h h(Keep h H)(N.le_refl _));intros;unfold Yl;now rewrite Mem. }
enough(Post:I t)by exact(proj2(proj2 Post)).
refine(YbND Ydm start I Yaan YKZ Same eq_refl _ s None t At(conj Initial(conj Slot(fun h _=>YgCk s l _ h)))Run Logic.I).
unfold YKZ,Yaam;cbn[fst snd];apply YbN6.
- apply YbNA;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&SlotX&Origin)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ynj Ydm=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydm start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6c start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf6a en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|split].
*unfold Yl;rewrite(Cells _ Pub);exact SlotX.
*intros stop Pt.
refine(YgCm s en z parent l(w2n hp)cursor stop(fun _=>False)entry rv Mx Fr Earg Lg SlotX Ord _(Origin cursor H)Pt Body).
destruct Owned as(l0&data&n&cap&L&V&Low&Gap&Pos&Fit&Span&_).
rewrite SlotX in L;injection L as<-.
exists data,n,cap;refine(conj H(conj Hi(conj V(conj Pos(conj Fit(conj Low(conj Gap(conj Span _)))))))).
intros a Bad;contradiction.
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Yn2 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCb F _ Yx(fun _=>false)_ _ _ x z r(YJ _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbxU.
Module QbxV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkf QZ QT QU Q4D QDE QD7 Qaa Qao QQ Qac Qab Qma QN QCE QbAC Qae Ql0 QUd Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Theorem YhHE {F}(s t:state 64 F)ev tab keys nodes ord cap size stride hp rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->Ynq s tab keys nodes ord cap size stride ->Ysh tab keys nodes ord ev stride cap ->Yl s ev 136=panSem.Word tab ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) -> (forall base len,YeO t ev base len ->YeO s ev base len \/w2n hp<=w2n base) /\ (forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
Proof.
intros M Fr Dst R(O1&O2&O3&O4&O5)Pub H Al Max Run.
set(P:=fun x:state 64 F=> (forall base len,YeO x ev base len ->YeO s ev base len \/w2n hp<=w2n base) /\ (forall a,w2n tab+88<=w2n a ->memory x a=memory s a) /\ exists h,Yn x h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy).
enough(Post:P(Yj t))by exact(conj(proj1 Post)(proj1(proj2 Post))).
refine(Ybku s P(proj1 M)_ t rv Run _).
2:{ split;[intros;now left|split;[intros;reflexivity|exists hp;exact(conj H(conj Al(conj(N.le_refl _)Max))) ]]. }
intros entry finish v At Set_(Origin&Old&cursor&Ptr&A&Gain).
destruct(Ybl0 s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(Yf7G s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory finish a=memory entry a).
{ intros a Above;apply(Yf5t entry finish tab keys nodes ord key a cap size stride(Word val)v Re Me T K V Set_); [change(w2n Yy)with scratchStart;lia|unfold YFd,YtG;repeat split;right;lia]. }
assert(High:w2n tab+88<=w2n(ev+n2w 136)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Slot:Yl entry ev 136=Word tab)by(unfold Yl;rewrite<-Pub;exact(Old _ High)).
assert(Slot':Yl finish ev 136=Word tab)by(unfold Yl;rewrite Keep by exact High;exact Slot).
split.
- intros b len Seg.
destruct(YgsI entry finish tab keys nodes ord key ev cursor cap size stride(Word val)v Re Me T K V Set_ Ptr Slot Slot' b len Seg)as[Prev|New];[exact(Origin b len Prev)|right;lia].
- split.
+intros a Above;exact(eq_trans(Keep a Above)(Old a Above)).
+destruct(Yf6V(Yh guestFn_htab_set)entry finish cursor _ ltac:(vm_compute;reflexivity)Me Ptr A(proj2 Gain)Set_ Logic.I)as(top&Pt&Aligned&Span).
exists top;refine(conj Pt(conj Aligned _));lia.
Qed.
End QbxV.
Module QbxW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbSl QZ QT QU Qmo Qao QaG QaP QQ QJ Qab Qnc QN QaT Qae Qad QbxP QbxU QbxV QbAC QfC QbAV QG3 QIr QeC QD7 Qaa.
Import SourceSemantics.
Import QbwG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem YhHF(start s mid en t:state 64 HostMemory.HostMemory)parent previous hp dst rv:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydm start Yoc s ->mapped s ->Yn s hp ->aligned 3 hp ->YcF s parent previous ->evaluate(Yoc,s)=(None,mid) -> (forall a,a<>(parent+n2w 96)%w ->memory en a=memory mid a) ->globals en=globals mid ->memaddrs en=memaddrs mid ->mapped en ->Ya en(strlit "dst")dst ->Yl en parent 136=panSem.Word dst ->evaluate(Yh guestFn_htab_union_into,en)=(Some(panSem.Return rv),t) ->YhEv t parent/\YhH2 s t parent hp.
Proof.
intros M Fr Ev H Max At Ms Hs Al(tab&k&n&o&cap&size&stride&Sl&Ready&Order&Own&Gap&Above&_)Loop Store G D Me Dst Target Union.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Own as(l&data&count&c&Slot&Vec&Low&End&Pos&Fit&Room&Sep).
specialize(Above l Slot).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y7J s parent hp tab k n o cap size stride Hs Ready Order)as Band.
assert(Safe:forall a,Yy3 s tab parent a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|A]];try(rewrite Off by lia;right;lia);specialize(Band a A);lia. }
destruct(Yf85 start s mid parent hp(Yy3 s tab parent)M Fr Ev H Max Safe(or_introl eq_refl)At Own Loop)as(_&Keep).
assert(High:forall a,Yy3 s tab parent a ->memory en a=memory s a).
{ intros a Cell;rewrite Store;[exact(Keep a Cell)|].
intro E;subst a;destruct Cell as[Eq|[Eq|A]].
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- specialize(Band _ A);rewrite Off in Band by lia;change(w2n hp<=scratchStart)in Max;lia. }
assert(SlotE:Yl en parent 136=panSem.Word tab)by(rewrite<-Sl;apply High;right;now left).
rewrite SlotE in Target;injection Target as<-.
destruct(Yf6V Yoc s mid hp None ltac:(vm_compute;reflexivity)Ms Hs Al Max Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(He:Yn en cursor)by(unfold Yn;rewrite G;exact Ptr).
assert(Re:Ynq en tab k n o cap size stride).
{ refine(YVc s en tab k n o cap size stride Ready _ _ _).
- rewrite D;exact(proj1(evaluate_invariants _ _ _ _ Loop)).
- intros low(h&Ph&B);unfold Yn in Hs;rewrite Hs in Ph;injection Ph as<-.
exists cursor;split;[exact He|lia].
- intros;apply High;right;now right. }
destruct(YhHE en t parent tab k n o cap size stride cursor rv Me Fr Dst Re Order SlotE He Align(proj2 Span)Union)as(Origin&Upper).
split.
{ refine(YhEw t parent tab k n o cap size stride _(proj1(Yf5v en t tab k n o cap size stride rv Me Dst Re Union))).
unfold Yl;rewrite Upper by(rewrite Off by lia;lia);exact SlotE. }
split.
- intros base len Seg;destruct(Origin base len Seg)as[Prev|New];[left|right;lia].
refine(YCc s en parent tab base len Sl _ _ Prev).
+apply High;right;now left.
+intros i I;apply High;right;right;left;rewrite Yo by(pose proof(w2n_lt parent);cbn in I;lia);cbn in I;lia.
- exists l;split;[exact Slot|split].
+unfold Yl;rewrite Upper by(rewrite Off by lia;lia);rewrite<-Slot;apply High;now left.
+intros top Pt.
destruct(Yf6V(Yh guestFn_htab_union_into)en t cursor _ ltac:(vm_compute;reflexivity)Me He Align(proj2 Span)Union Logic.I)as(h&Ph&_&Grow).
unfold Yn in Ph,Pt;rewrite Pt in Ph;injection Ph as<-.
refine(YgCl s mid t l _ cursor top _(proj1 Grow)_).
*refine(YhHD start s mid parent hp l(fun a=>a=(parent+n2w 88)%w)M Fr Ev H Max _ eq_refl At _ Slot Loop cursor Ptr).
-- intros a ->;right;rewrite Off by lia;lia.
-- exists l,data,count,c;refine(conj Slot(conj Vec(conj Low(conj End(conj Pos(conj Fit(conj Room _))))))).
intros a Eq;apply Sep;now left.
*intros i I;unfold Yl;rewrite Upper by(rewrite Yo by(pose proof(w2n_lt parent);lia);lia).
apply Store;intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbxW.
Module QbxX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qlk QaD QbSl QbxP QbxW QaMb QZ Qta QT Qag Q8K Qck Qmo Qao QfC Qam QaG QdO QQ Qac Qaz Qo9 Qaf QJ Qbu Q4E Qma Qnc QN Qap QaT QiF Qae QaA Qad QbwG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match Yuh with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhHG(start s t:S)parent previous hp rv:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydm start YWB s ->Yn s hp ->aligned 3 hp ->YcF s parent previous ->evaluate(YWB,s)=(Some(panSem.Return rv),t) ->YhEv t parent/\YhH2 s t parent hp.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfQp _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfQp _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfQp _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfQp _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yoc Yuh,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydm start(Seq Yoc Yuh)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(YdA Yoc Yuh _ _ _ ltac:(intros a b v E;exact(YfF Yoc eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcV _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynj Ydm=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL6 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yp5 in End;subst u4.
destruct(YaB YE union_site b)as(j&W).
destruct(YBE _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydm start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf7y start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yl en parent 136=panSem.Word dst).
{ unfold Yl;rewrite Eq,Mem;apply Qbu.loaded_word. }
assert(Fe:YcF entry parent previous).
{ refine(Yop s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhHF start entry mid en fin parent previous hp dst val M Fr Ev Hp Hi ALoop Men H Al Fe Loop Cell Ge De(path_mapped _ _ _ _ M AUbody)D Target Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
unfold YhEv,YhH2,YeO,YgCj,Yl,Yn in Post|-*.
rewrite Mt,Gt;exact Post.
Qed.
End QbxX.
Module QbxY.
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
Import Qlk QbSl QbxP QbxX Quz QZ QT QU Qmo Qaa Qao QfC QbDm QQ QwD Qac Qaz Qbm QJ QaS Q4E QeC Qma QY QN QBx Qap QbDn QPy QiF Qae Qba Qad QbwG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhHH(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcF s parent prec ->evaluate(Ydm,s)=(None,t) ->YhEv t parent/\YhH2 s t parent hp0.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbO4 Ydm s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaB YE Ydm s)as(k&W).
destruct(YBE _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=YaxV s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLG parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaxV;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfQi en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycn en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfQa s u parent child YWB(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbJ _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YB9 parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YB9 parent(parent+n2w 136)%w/\YB9 parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals u))by(intros low Lw;unfold YaK in*;rewrite G;exact Lw).
assert(KO:forall a,Yev s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfQf s parent prec hp0 a(Yfi _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(Yop s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yn u hp0)by(unfold Yn;rewrite G;exact H0).
destruct(YhHG s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as(Extent&Del&l&Slot&End&V).
assert(Post:YhH2 s last parent hp0).
{ destruct Pk as(tab&keys&nodes&ord&cap&size&stride&Sl&_& (_&_&_&_&Top) &_).
split.
- intros b len Seg;destruct(Del b len Seg)as[Old|New];[left|now right].
refine(YCc s u parent tab b len Sl(Keep _(proj1 H136))_ Old).
intros j J;apply Keep,Num;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia).
cbn in J;intuition lia.
- unfold Yl in Slot;rewrite Keep in Slot by exact(proj2 H136).
exists l;split;[exact Slot|split;[exact End|]].
assert(K:forall i,List.In i[0;8;16] ->Yl u l i=Yl s l i).
{ intros i I;apply KO;right;exists l;split;[exact Slot|exists i;auto]. }
intros top H d c D C Small;specialize(V top H d c D C Small).
rewrite(K 0 ltac:(cbn;auto)),(K 16 ltac:(cbn;auto))in V;exact V. }
split;[unfold YhEv,YeO,Yl,Yn in Extent|-*;cbn[set_locals memory globals];rewrite Mz,Gz;exact Extent|].
unfold YhEv,YhH2,YeO,YgCj,Yl,Yn in Post|-*.
cbn[set_locals memory globals];rewrite Mz,Gz;exact Post.
Qed.
Theorem YhHI(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcF s parent prec ->evaluate(Ydm,s)=(None,t) ->YhH2 s t parent hp0.
Proof.
intros M Fr Gap Ev Ch H Max Al Full Run.
exact(proj2(YhHH s t parent prec hp0 child M Fr Gap Ev Ch H Max Al Full Run)).
Qed.
End QbxY.
Module QbxZ.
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
Import Qb3 Q97 QbbU QU Qmo Qao QfC QqO QUD QeG QQ QX4 QeC QN QbAB QbAC QbdN QblH QbxY QbxP QmN QaQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhHJ(s t:S)bs tx msg fence first parent:Prop:=forall b len,YcH t parent b len ->24<=len ->YcH s parent b len \/ (w2n msg+176<=w2n b/\ exists owns,Y7 t bs tx msg fence first owns/\owns b len).
Lemma YhHK(s u t:S)bs tx msg fence first parent:YhHJ s u bs tx msg fence first parent ->Ycb u t bs tx msg fence first -> (forall b len,YcH t parent b len ->YcH u parent b len) ->YhHJ s t bs tx msg fence first parent.
Proof.
intros R P B b len A Size.
destruct(R b len(B b len A)Size)as[Old|(Low&owns&Rt&O)];[now left|].
right;split;[exact Low|exists owns;exact(conj(P owns Rt)O)].
Qed.
Theorem YhHL(u t:S)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->YhHJ u t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf6W u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgWA u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:Yg0 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YrX u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf6S u t None _ _(proj1 M)Run);cbn;auto. }
destruct(YhHH u t parent previous hp child M Fr Above(proj1(proj1 I))Ch Ptr Limit Al Pk Run)as(Extent&Del&l&Slot&End&Origin).
intros b len Alloc Size.
destruct Alloc as[Rel|(v&cap&V&Data&Cap&Small&Heap& ->)].
- destruct(Del b len Rel)as[Old|New];[left;now left|right].
exact(Ygbh u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b len(proj1 L)Post New Size(proj2(Extent top P b len Rel))).
- rewrite End in V;injection V as<-.
destruct(Origin top P b cap Data Cap Small)as[(D0&C0)|(New&Fit&_)].
+left;right;exists l,cap;auto 8.
+right;exact(Ygbh u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b(8*cap) (proj1 L)Post New Size Fit).
Qed.
End QbxZ.
Module Qbxa.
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
Import Qb3 Qao QN QblH QbxY QbxP QmN QaQ QbxZ QbxQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhHM(s t:S)parent(hp:word 64)bs tx msg fence first:Prop:=forall b len,YcH t parent b len ->YcH s parent b len \/ (w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\ exists owns,Y7 t bs tx msg fence first owns/\owns b len)).
Lemma YhHN(s t:S)parent hp bs tx msg fence first:YhH4 s t parent hp ->YhHJ s t bs tx msg fence first parent ->YhHM s t parent hp bs tx msg fence first.
Proof.
intros O R b len A.
destruct(classic(YcH s parent b len))as[Old|New];[now left|right].
split;[destruct(O b len A);tauto|intro Size;destruct(R b len A Size);tauto].
Qed.
Lemma YhHO(s u t:S)parent hp bs tx msg fence first:YhHM s u parent hp bs tx msg fence first ->Ycb u t bs tx msg fence first ->forall b len,YcH u parent b len ->YcH s parent b len \/ (w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\ exists owns,Y7 t bs tx msg fence first owns/\owns b len)).
Proof.
intros O P b len A;destruct(O b len A)as[Old|(Low&R)];[now left|right].
split;[exact Low|intro Size].
destruct(R Size)as(H&owns&Rt&Own);split;[exact H|exists owns;exact(conj(P owns Rt)Own)].
Qed.
Lemma YhHP(s t:S)parent hp bs tx msg fence first:YhHM s t parent hp bs tx msg fence first ->YhH4 s t parent hp.
Proof. intros O b len A;destruct(O b len A)as[Old|(Low&_)];auto. Qed.
End Qbxa.
Module Qbxb.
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
Import Qbgb Qa2 QsL Qyh Qaa Qao Qb9 QbA QQ QzF QJ Qpz Qnl QN QSd Qcs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Let keys:=strlit "ev"::strlit "cur_cont"::Yzh.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHQ(s t:S) (parent prev:word 64) (Gap:w2n prev+104<=w2n parent):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxU s scratchStart(w2n prev) ->evaluate(Ytj,s)=(None,t) ->Ycb s t bs tx msg fence first.
Proof.
intros Fr M End Range Run owns Rt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yde9 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Yje s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply K;now left.
Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHR(s t:S)parent r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(YjE,s)=(r,t) ->Ycb s t bs tx msg fence first.
Proof.
intros M Fe Ev Run owns Rt.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Yje s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply HK;lia.
Qed.
End Dispatch.
End Qbxb.
Module Qbxc.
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
Import Qbx7 QbxT QbxQ QbxN QbxO QbxS QbxR QZ QBm Qag QU QXw Qck Qcu QsL Qyh Qao Qb9 QbA QaG QK6 QQ QuO QJ Qab QN QcG Qbxa Qb3 Qbxb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHS(en s last origin:S)result parent prev child empty hp bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcu.finish_body en Yeo s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) ->return_view last parent prev -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=Ykj) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAx)) ->reached Qcu.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhHM origin v parent hp bs tx msg fence first) ->YhHM origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch View Account.
assert(Split:exists t r,evaluate(YjG,s)=(r,t) /\ ((r=None/\evaluate(YjE,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YjG YjE,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGV Qcu.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
assert(Keep:forall q,YhH0 parent prev q ->memory last q=memory v q).
{ intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
pose proof Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
refine(YhE YjE t q(proj1 Mt)_(YjE,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxd as(Calls&Glob&Checked).
apply(YCY _ _ _ _ _ _(proj1 Mt)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhH0,YQU in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
}
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow(YhH7 v last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhH9 v last parent).
{ refine(YhHC v last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhHB in W;unfold YQU;lia. }
intros b len Alloc.
refine(YhHO origin v last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(Yfc v t last _ _ _ _ _(Ya4 v t _ _ _ _ _ Frame)_).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|intros owns Rt;exact Rt].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhHR _ _ _ _ _ t last parent _(YI _ _ _ _ Run M)Fr Ev Release).
Qed.
End Qbxc.
Module Qbxd.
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
Import Qb4l QZ QBm Qa2 QT8 Qao Qake QqO QQ QUm Qjh QSy QbEA QN Qbs Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhHT {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpF,s)=(None,t) ->exists hp top,table_heap_frame s t hp top/\ forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRh s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists hp,top;split.
2:{ intros k I;refine(YbN k _(YbK k 8)YpF _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yq3;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUH s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
End Qbxd.
