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
Module Qbvc.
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
Import QjC QgW QGC Qbr5 QdU QbZK QE2 Qbi4 QT QU Qan Qgy QbO Qai QJ Qaj QY Qbi QaL QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhDA input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YsK s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YsK s u bs tx msg fence first).
refine(proj2(YNH input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj(proj1 I) (Ywt s s bs tx msg fence first eq_refl))_ _ _ _ Call)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh43 bs pl rows n bo arr tx log builder msg fence first u w L Frame)) (YqW s u w _ _ _ _ _ Read(Ywt u w _ _ _ _ _ Frame))).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YJl u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post(YqW s u w _ _ _ _ _ Read(Yxq u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YiT s en bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yx _)Fr)(f_equal(@memaddrs 64 _)Fr)(f_equal(@be 64 _)Fr))as(_&Cache&Ix).
assert(Step:YsK en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+assert(Mode:Yec en bs tx key).
{ destruct Key as[Low|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Ygl en bs tx key Ix Mode)as(Tx&Bl).
exact(YgSJ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L).
+destruct(YlT en bs tx msg fence first key(Ycf s en _ _ _ _ _ _(fun X V=>proj1(Ywt s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
exact(YgnJ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L). }
exact(conj(proj1(Step _ L)) (YqW s en last _ _ _ _ _ Read Step)).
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
Import QjC Qjr QbYT Qbi9 QA3 Qbi2 QbYK Qbvc QbZX QGC QbiA QdU QbZW QbZb QE2 QbZc Qb3 Qih QT QU QrY Qaw Qan QaF Qaa Qah Qni Qgy QQ QbO Qa9 QbF Qod Qac Qai Qaq QJ Qab QY QN Qdm SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YhDB input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached main start Yz o ->Yl h=Yl o ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,w2n rec<=w2n p ->scratchStart<=w2n p/\w2n rec<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUv q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya7 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Ywh boot o lower M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
pose proof Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaM _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e&r&_&R&_&Lo&_).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as<-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgPU input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Definition YhDC:=List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem YhDD input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yar=Some(ValWord(n2w 255)) ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcD bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybw o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f YhDC ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n rec<=w2n p ->memory z p=memory x p/\YsK x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaM _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YhDB input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygr o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgSZ y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[exact(Keep addr High)|].
exact(YqW x y z _ _ _ _ _(Ywt x y _ _ _ _ _ eq_refl) (YgSh y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)).
- destruct(YU2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yec y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpH y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygl y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
split.
2:{ exact(YqW x y z _ _ _ _ _(Ywt x y _ _ _ _ _ eq_refl) (YgSg input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))). }
exact(YgSb y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgnC input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(YiT x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(YqW x c z _ _ _ _ _(Ywt x c _ _ _ _ _ eq_refl) (YhDA input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v D(reached_trans _ _ _ _ _ _ Visit Into)U P Tc eq_refl(YgU x c bs tx msg fence first key(Ya3 x c bs tx msg fence first eq_refl)Key)Floor Call Bound)). }
exact(YgnS input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgU x c bs tx msg fence first key(Ya3 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgnR input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qbvd.
Module Qbve.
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
Import QE2 QUt QZ Qaa Qao QfI QFv QsP QbF Qbd QgR QaS QeK QlS QN Qar QU4 Qru.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YhDE {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first(sp:word 64):nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->memaddrs z=memaddrs en -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) -> (forall low,YaK low(globals en) ->YaK low(globals z)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->YsK en z bs tx msg fence first ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz&Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YA b len a ->memory z a=memory en a)by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YCZ en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfg en ev rec Act))).
- destruct(Ymt _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfg en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YSX en ev rec tail Px)as(hp&Hp).
split.
- apply(YfXo en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+exact Grow.
+intros a A;destruct(Yzx en ev rec hp a(Yfg en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YKS en ev rec hp a(Yfg en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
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
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YC2 en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj Ob Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qbve.
Module Qbvf.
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
Import Qjr Qbvb Qbvd QdU Qbve QT Qan QaF QsP QQ Qa9 Qac Qai Qaq QJ Qab QN Qdm SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDF input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yar=Some(ValWord(n2w 255)) ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcD bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybw o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f YhDC ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(YhDD input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base&cap&sp&_&_&Sp&Le&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Hit)(Yaa _ _ _ _ At))as Mx.
destruct(YhD9 x z f args body ls rt v sp Mx Name En Call Sp)as(Keys&Grow).
exact(YhDE x z o root stack ev rec tail l bs tx msg fence first rec(proj1 Bo)J(proj1(evaluate_invariants _ _ _ _ Call))Keys Grow(N.le_refl _) (fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End Qbvf.
Module Qbvg.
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
Import Qjr QbvX QbvY QbvZ Qbva Qbvf Qbvd Qb8T QdU QJN QC8 Qr2 Qat QT QkL Qan QaF QaG QbI QsP QQ Qa9 Qac Qai Qaq QJ QaW Qab QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDG input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yr6 msg tx s ->Ygg s tx ->Ykp s bs tx msg fence first ev ->Yad s ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(Y9R base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhD4 main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaP _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(YhD3 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(Yad(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhD5 h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(YjV s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhDF input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbvd.YhDC map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhD2 s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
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
Import SourceSemantics Parameters.
Import QbBQ QbXG QoF Qp6 QZ QT Qag QbBS QbBR Qav Qcl Qaa Qao QfI QaG Q2m QQ QBW Qwk Qac Qfm Qf4 Qaf Qaq QJ QaS QN QbAX QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
Theorem YhDH input ctxt s0 k en t ev rec hp rv(P:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YE en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcC en ev rec -> (forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(ev+n2w 88)%w ->Yje en ev P -> (forall a,Yep en ev a ->P a \/scratchStart<=w2n a) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YcC t ev rec/\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfDT en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(Yoi en t ev rec Pk(YA3 en t Me(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbBS.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnV emitter en(w2n hp)(proj1 Me)NoReset YfDR Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbBS.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbBS.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:YN ProofBatch0082.QbBS.log_site(strlit "log_append")ProofBatch0082.QbBS.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfDS input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yje x ev P).
{ pose proof Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Ye4,Yj;repeat split;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Yds x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbBS.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Yds x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbBS.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)by(intros p I;specialize(Range p I);lia).
destruct(Yf7e(set_locals ls(dec_clock x))z ev entry h v P Mx Fr Ptr(proj2 Bound)Band P88 Px Name Log Ex)as(_&K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(Y06 input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p[->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:YcC x ev rec).
{ apply(Yoi en x ev rec Pk(YA3 en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(Yf85(set_locals ls(dec_clock x))z ev rec entry h v Active Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
apply(Yoi z t ev rec Pz(YA3 z t(YI _ _ _ _ Ex Mx)(YI _ _ _ _ Run Me))).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
Qed.
End Qbvh.
Module Qbvi.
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
Import QbXE Qbvh QUt QZ QT Qa2 QGI Qfb Qaa QfI QsP QbDX QbDV QQ QbF QBW Qwk Qac QJ QaS QeK QlS QaQ QN QG QU4 Qae Qru Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YhDI input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s -> (forall hp owns,YZ s bs tx msg fence first owns ->Yn s hp ->YfOe s s ev hp bs tx msg owns tail) ->evaluate(Yh guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N((Sx&Px&Plx&L88) & (owns&Ren&Res) &Obs)Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor&_&_&_&Hc&Ac&Lim&_).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act&Tl&Asep).
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
change(w2n Yy)with scratchStart in Lim.
pose proof(YfOf s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=YfOg s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off&O& ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y7j s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:Yje s ev P)by exact(YfOh s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yy)in Lim.
assert(Owned:forall a,Yep s ev a ->P a \/scratchStart<=w2n a).
{ intros a[(tb&T&Del)|(ld&L&i&I& ->)].
- rewrite P136 in T;injection T as<-;left;left;exact Del.
- destruct Own as(ld' &data&n&cap&Slot&Vec&Low&Gap' &_).
rewrite L in Slot;injection Slot as<-;right;rewrite Yo by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(YhDH input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe(proj1(proj1 Sx))Hc Lim Act Band P88 Hbig Owned Run)as(Final&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name YfOb ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key(preserves_key key 12)(Yh guestFn_emit_transfer_log))YfOb=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(YbP _ _(YbL name 12)_(Ok name I)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
destruct(YgMP s t _ cursor rv(or_introl eq_refl)M Hc Ac Lim Run)as(stop&Hst&Ast&Lo1&Hi1).
assert(Grow:forall low,YaK low(globals s) ->YaK low(globals t)).
{ intros low(h&Hh&L1&U1);exists stop;split;[exact Hst|unfold Yn in Hc;rewrite Hc in Hh;injection Hh as<-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yj s pp 136=panSem.Word tp ->memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as<-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(Ymt _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfg s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(YfOa s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(Yoi s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ymt _ _ _ _ _ N pp q I)as(Above&Frq).
destruct(YSX s ev rec tail Px)as(hps&Hps).
pose proof(Yfg s pp q(Tl pp q I))as(tq0&ok0&on0&oo0&oc0&sz0&st0&Q0&_&Oq0&_&Rq0&_).
pose proof Oq0 as(Q01&Q02&Q03&Q04&Q05).
pose proof Hps as Hq;unfold Yn in Hq,Hc;rewrite Hc in Hq;injection Hq as<-.
destruct(Yzx s pp q cursor a(Yfg s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+destruct(YKS s pp q cursor a(Yfg s pp q(Tl pp q I))Frq Hps A X)as(b&len&Rs&Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+apply Kev;lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yj s ev 136=panSem.Word tb)by(unfold Yj in*;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as<-.
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I0;unfold Yj;apply Keep;left;right;right;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yf84 s t tab sd a Hdr).
assert(T8:Yj s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(Yfg s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136&Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YC2 s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yj in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+refine(YfON s t cursor stop bs tx msg fence first((ev,rec)::tail)owns Ren Res(Yf89 s ev rec tail Act Tl)Hc Hst Ast(conj Lo1 Hi1)_ _ Dom Be _ Kfive).
*apply Kg;cbn;tauto.
*apply Kg;cbn;tauto.
*intros a A;apply Keep;right;right;left;left;exact A.
+intros a H;rewrite<-(Obs a H);destruct H as([A|A] &_);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End Qbvi.
Module Qbvj.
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
Import QbY8 Qrp QE2 QJN Qaa QsP QbDX QbF QAk QeK QaQ QN Qae Qru.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhDJ {F}(s x:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->rj_inv s ev rec tail l bs tx msg fence first x ->Ykp s bs tx msg fence first ev ->YVp s ev tail ->YsK s x bs tx msg fence first ->YgOx s x ev ->forall hp owns,YZ x bs tx msg fence first owns ->Yn x hp ->YfOe x x ev hp bs tx msg owns tail.
Proof.
intros N(_&Tl&_) ((_&Px&_&L) &_&Obs)Res Apart Step(Pub&Words)hp owns Rt H.
assert(Rx:Ykp x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G&own&T&O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:YVp x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(Ymt _ _ _ _ _ N p r I)as(High&Fr).
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab&ok&on&oo&oc&size&stride&T&_& (O1&O2&O3&O4&O5) &_&B&_).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite Yo in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(YC2 s x p tab base len T _ _ Seg).
- apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h&_&_&_&Top&_&Limit&_).
unfold Yn in Top;pose proof H as Hp;unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
destruct(YgCd x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)as(d&n&c&_&_& (Data&_&Cap) &Pos&_&_&_&End&Clear).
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
End Qbvj.
Module Qbvk.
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
Import Qjr Qbvg QbZ3 Qbl7 Qbvi Qbvj QbYL Qb8T Qrp QbiB QdU QE2 QJN QC8 Qr2 Qih Qat QT QkL Qan QaF QbI Qah QsP QQ Qa9 Qac Qai QJ QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YhDK input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yr6 msg tx s ->Ygg s tx ->Ykp s bs tx msg fence first ev ->Yad s ev ->YVp s ev tail ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(Y9R base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(proj1 B)as N.
refine(YhDG input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(Ygsf input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
pose proof(YgnT input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YGV s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
exact(YhDI input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v D Map(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))N(YjV x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) (YhDJ s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X)) (YjV x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(YqW s x y _ _ _ _ _ Rel(Ywt x y _ _ _ _ _ eq_refl))Header)Run).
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
Import Ast HostMemory.
Import Qjr QnS Qbvk Qbkl Qbrc QblH Qrp QbWa QbWZ Qe4 Qbuv Qnf Qzw Qbfw Qt4 Qbrg QbOa QC8 QbWV QcM Qat QT Qaw QZy Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qah Qcs QyX QaE Qn2 Qbr QaR QQ QaI Qb8 Qac Qai QaA Qlk QJ QY QN QG Qap Qay Qd2.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhDL input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yq6 head edge ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo -> ~YhC3(dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(n2w 255)) ->Head y/\YbX start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh4x input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
destruct(Ye8 x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yab guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Yka _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yn6 bs tx msg fence first x en eq_refl Targets)as Ready.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
pose proof Je as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:Ycj en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))).
assert(Apart:YVp en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(YhDK input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P(path_mapped _ _ _ _ M Sys)Here Fetch B Loc Order ltac:(lia)TimeSys Len Orders Marks(proj1(proj1 Good)ev E)Buf Apart u Call)as(Post&PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(Yh4s cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path FromHead TimeSys _ ltac:(lia)Fetch Call After Before Je Orders Ready Good Len L0 PL O BA Low SP Nib FP FB Ge(ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(Ygsq en bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia)Before After Orders Marks Good Len B Loc Order Fetch Call)as Advance.
destruct(Y9A en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)as(ws&item&initial&Placed& (Gap0&Safe) &Live0&Prefix).
destruct(Yfyy en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)as(kept&Common&Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed(conj _(fun parent A q I=>Safe parent A q(proj1(Sub q I))))Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qbvl.
Module Qbvm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QnS Qe4 Qnf Qjv Qbfw Qbk7 Qbre Qbrg Qbrf QbT8 QC8 QbWV QcM Qat QZ QT Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QaG QbI Qah Qcs QyX QaE Qbr QaR QQ QaI Qb8 Qac Qai QaA Qlk QJ Qab QY QN QG Qap QdS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhDM input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yq6 head edge ->Yb6 x tx ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(n2w 71)) ->Head y/\YbX start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh4y input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
destruct(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Ye8 x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yn6 bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm&target&Msg&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:Yb6 en tx).
{ apply(Yh7 x en tx Fields);intros;reflexivity. }
split.
{ refine(YgDT main sys en u root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)Here Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(Ygr en en h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eq(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))))as(_& (X&R0&_) & (_&Lh) &Ih).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Fh:Yb6 h tx).
{ apply(Yh7 en h tx Fen);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory en). }
destruct(proj1(Yn6 bs tx msg fence first en h Eq Ren)ev(proj1(proj1(proj1 X))))as(ch&tgt&PtrH&TgtH&Kh&Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(Yh4u input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ch tgt D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh)))))Run Good)as(By&Jy&_).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head Yz en).
{ refine(Yka _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(Yh4v input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0)). }
right;intros items Rows.
destruct(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as(ws&item&_&Work&_&_&_&Prefix&_).
exact(proj2(Ygqh input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items ws item kb D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End Qbvm.
Module Qbvn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnS QbWZ Qe4 QeD Qbuv Qnf Qbux Qbfw Qbvm QC8 QcM QT Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QaE Qbr QaR QaI Qb8 Qbd Qai QaA Qb9 QJ QN QgD QG Qap QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfY start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDN(codes:list N) (s t:S)j:Prop:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\~Ysj s b/\ (List.In(w2n b)codes \/160<=w2n b<=164/\YhC3 s)).
Definition YhDO(codes:list N):Prop:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->clock y=cut ->Yli x ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YhDN codes(dec_clock x)y j ->Head y/\YbX start y.
Theorem YhDP input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq6 head cut -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Yb6 x tx/\YeW bs tx msg fence first x/\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhDO YhCC ->YhC6 start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Rest] &_)]|(NC&pc&b&Pc&Fetch&NE&NS&Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&Targets&kb&Layout).
unfold w2w in Fetch;rewrite<-Byte in Fetch.
rewrite Eq in*.
exact(YhDM input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qbvn.
Module Qbvo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnS Qbvl QbvU QbWZ Qe4 QeD Qbuv Qnf Qzw Qbfw QC8 QbvT Qbvn QcM QT QZy Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QaE Qbr QaR QaI Qb8 Qbd Qai QaA Qb9 QJ QN QgD QG Qap Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfY start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDQ(codes:list N) (s t:S)j:Prop:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\~Ysj s b/\ (List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\YhC3 s)).
Definition YhDR(codes:list N):Prop:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->clock y=cut ->Yli x ->Head(dec_clock x) ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YhDQ codes(dec_clock x)y j ->Head y/\YbX start y.
End Boundary.
Theorem YhDS start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq6 head cut -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ YeW bs tx msg fence first x/\YfW x bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeo=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhDR start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCw ->YhDO start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhCt.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhCx _ Byte No))))))]. }
destruct(classic(YhC3(dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhDL input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qbvo.
Module Qbvp.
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
Import QcC QbWX QbOJ QeK Qau.
Open Scope N_scope.
Import ListNotations.
Import Qbm9 Qbbk QbR QlS.
Lemma YhDT(p r top:word 64)tail:List.In(p,r)tail ->exists child,List.In(child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u)rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as<- <-;exists top;now left.
- destruct(IH u I)as(child&J);exists child;now right.
Qed.
  Lemma YhDU(s:state 64 HostMemory.HostMemory)ev rec tail bs pl tx msg fence first ws item:YaI s ev rec tail ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yaz s ws item ->Yk9 pl bs msg item -> ~YgKr s ev msg ->YxN s msg ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yau(YeP s p)item.
Proof.
intros C(owned& (_&_&_&_&_&_&_&BT&TF&FM&_) &Own)Cache Loc Active Clear p r I.
assert(No:~YgKr s p msg).
{ destruct I as[E|J].
- injection E as<- <-;exact Active.
- destruct(YhDT p r rec tail J)as(child&Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_&End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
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
Import QZ QDK Qbv Qgi Qhv Qc1 FrameIterationWork Qa5 Qbr QaR QbF QAk Qab Qa3 Qru.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition saved_mark(s:S)r:Prop:=Yj s r 16=panSem.Word(n2w 0) \/w2n(Y8(memory s)r 48)<=w2n(Y8(memory s)r 8).
Definition saved_marks(s:S)(fs:list(word 64*word 64)):Prop:=forall p r,List.In(p,r)fs ->saved_mark s r.
Lemma YhDV root stack fs:nested_frames root stack fs ->forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r[Eq|I].
- injection Eq as<- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as<- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.
Lemma YhDW(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yd9 s t ev rec ->saved_marks s((ev,rec)::tail) ->saved_marks t((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(YaM _ _ _ N)as((_&Gap&_) &_).
assert(Band:YcMU ev rec r).
{ destruct I as[Eq|I];[injection Eq as<- <-;now left|].
right;split;[exact(proj1(Ymt _ _ _ _ _ N p r I))|].
exact(YhDV _ _ _ N p r(or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(Y6W ev rec r i Gap Band B D)). }
unfold saved_mark,Yj,Y8;rewrite !K by lia;exact(Old p r I).
Qed.
Lemma YhDX(s:S)r parent prev kind m:saved_mark s r ->Yjd s r parent prev kind m ->kind<>n2w 0 ->w2n(Y8(memory s)r 48)<=w2n prev.
Proof.
intros[Bad|Bound] (_&V&K&_)NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(Y8(memory s)r 48)<=w2n(theWord(Yj s r 8)))in Bound.
rewrite V in Bound;exact Bound.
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
Import Ast HostMemory.
Import Qbvp Qbuv Qbfw QbkM Qbbk Qnn QbR QeK QN Qae Qbvq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Fixpoint packets_ordered(s:S)(frames:list(word 64*word 64)):Prop:=match frames with| []=>True| (ev,_)::tail=>packets_ordered s tail/\ forall b len,YcK s ev b len ->forall p r,List.In(p,r)tail ->forall a n,YcK s p a n ->w2n a+n<=w2n b end.
Definition Ysp(s:S):Prop:=forall ev rec tail,YaI s ev rec tail ->packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail).
Lemma YhDY s:Ysp s ->~YhC3 s.
Proof.
intros O(ev&rec&tail&Chain&l&data&cap&p&r&b&len&Slot&D&C&Small&Low&I&Rel&Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain))data(8*cap)_ p r I b len(or_introl Rel)).
right;exists l,cap;auto 6.
Qed.
Lemma YhDZ s t frames:packets_ordered s frames -> (forall p r,List.In(p,r)frames ->forall b len,YcK t p b len ->YcK s p b len) ->packets_ordered t frames.
Proof.
induction frames as[|[ev rec]tail IH];[auto|].
intros(Old&Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r(or_intror I))].
- intros b len A p r I a n B.
exact(Before b len(Back ev rec(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.
Definition YhDa(s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=forall p r,List.In(p,r)tail ->forall a n,YcK s p a n ->w2n a+n<=w2n hp.
Lemma YhDb s ev rec tail bs tx msg fence first hp:YaI s ev rec tail ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->YhDa s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(YhDT p prev rec tail I)as(ch&J).
assert(Edge:Yyi s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(Ygr9 s bs tx msg fence first p prev[]Single LogP)as RX.
destruct RX as(h&_&_&_&Top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
unfold Yn in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
exact(proj2(proj2(Bound a n Item))).
Qed.
Lemma YhDc s t ev rec tail hp:packets_ordered s((ev,rec)::tail) ->YhDa s tail hp -> (forall p r,List.In(p,r)tail ->forall b len,YcK t p b len ->YcK s p b len) -> (forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b) ->packets_ordered t((ev,rec)::tail).
Proof.
intros(Older&Before)Below Back Advance;split;[exact(YhDZ s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _(Below p r I a n Back)New)].
Qed.
End Qbvr.
Module Qbvs.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QnD Qbvr QbRv Qgi Qhv Qnn Qc1 Qaa FrameIterationWork Qa5 QbR QaG Qbr QaR QfP QbF Qb8 Qh3 QAk Qab Qg3 Qa3 QiA Qru.
Import Qbvq.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDd(s t:S)ev rec tail root stack child fresh kind msg:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Ysp s ->YE t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->saved_mark t fresh ->kind<>n2w 0 ->Yjd t fresh ev rec kind msg ->Yd9 s t ev rec -> (forall b len,YcK t ev b len ->YcK s ev b len) -> (forall b len,~YcK t child b len) ->Ysp t.
Proof.
intros C N(_&Full&_)Old Et Ct Mark NZ Link Obs Parent Empty e top rest(E&R&Chain).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
2:{ intros p r[Pair|I].
- injection Pair as<- <-;exact Mark.
- exact(YhDW s t ev rec tail root stack N Obs(proj2(Old ev rec tail C))p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(YhDZ s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
- injection Pair as<- <-;exact Parent.
- destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y3U s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhDe head n:YAa 1 head=Some n ->Ysp(Yc8 head).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(YdXn head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymq _ e r _ Ch _(spill_root(Yc8 head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q[Pair|I];[injection Pair as<- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev[]].
Qed.
Definition YhDf head(cut:N) (Valid:S->Prop):Prop:=forall a b,Qbr.driver_prefix head a ->Yan Yaq a=true ->evaluate(YR,dec_clock a)=(None,b) ->Yan Yaq b=true ->cut<clock b ->Valid a ->Valid b ->Ysp a ->Ysp b.
Lemma YhDg head cut(Valid:S->Prop)n:YAa 1 head=Some n -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Valid x) ->YhDf head cut Valid ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Ysp x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(YhDe head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After(Prior a P On ltac:(lia)) (Prior b(Qbr.prefix_next head a b P On Iter)Next After)(IH On ltac:(lia))).
Qed.
Lemma YhDh(s t:S):Yl t=Yl s ->Ysp s ->Ysp t.
Proof.
intros Frame Old ev rec tail(E&R&Ch).
assert(C:YaI s ev rec tail).
{ rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
exact(conj E(conj R(YhJ t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch))). }
split.
2:{ unfold saved_marks,saved_mark,QZ.Yj;rewrite(f_equal(@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(YhDZ s t _(proj1(Old ev rec tail C))).
intros p r I b len.
change(YcK(Yl t)p b len ->YcK(Yl s)p b len).
now rewrite Frame.
Qed.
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
Import QnD Qve Qbvr QbRv Qbfw Qgi Qhv Qnn Qaa QfI QbR QaG QbF Qbd QAk Qcp QeK QN Qa3 QiA Qae Qru Qbvq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YhDi(s t:S)ev rec tail root stack hp:spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->(packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)) ->YhDa s tail hp ->Ya6 t ev rec ->Yd9 s t ev rec -> (forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b) ->Ysp t.
Proof.
intros C N Full Old Below(Et&Ct&_)Obs Advance e top rest(E&R&Chain).
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _ C(proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
split;[|exact(YhDW s t ev rec tail root stack N Obs(proj2 Old))].
refine(YhDc s t ev rec tail hp(proj1 Old)Below _ Advance).
intros p r I.
destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y3U s t ev p r High Fr Above(Full p r I)).
Qed.
Lemma YhDj(s t:S)ev rec tail root stack bs tx msg fence first hp:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->Ya6 t ev rec ->Yd9 s t ev rec -> (forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b) ->Ysp t.
Proof.
intros C N(_&Full&_)Old Read Chain H.
exact(YhDi s t ev rec tail root stack hp(proj2(proj2 C))N Full(Old ev rec tail C) (YhDb s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.
Lemma ordered_pop(s t:S)child top ev rec tail root stack bs tx msg fence first hp:YaI s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->YuS s child top((ev,rec)::tail) ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((child,top)::(ev,rec)::tail) ->Yn s hp ->Ya6 t ev rec ->Yd9 s t ev rec -> (forall b len,YcK t ev b len ->YcK s ev b len \/w2n hp<=w2n b) ->Ysp t.
Proof.
intros C Nested(_&Full&_)Old Read Chain H.
pose proof(YhDb s child top((ev,rec)::tail)bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top((ev,rec)::tail)C)as((PrevOrd&_) &Marks).
assert(Order:packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r(or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
refine(YhDi s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r(or_intror I)).
- intros p r I;exact(Bound p r(or_intror I)).
Qed.
End Qbvt.
Module Qbvu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbau QbWa QbWZ QbiQ QOG Qbvs Qbvt Qbvr Qnf QbSU Qbav Qbaw Qbfw Q9v QUt QZ QlQ Qfb Qd5 QaF Qaa Qcn FrameIterationWork QbU QfI QbR QaG Qcs QaE Qbr QQ QbF Qbd Qwk Qac Qh3 QaA Qb9 QbD7 QpS QrL QeK QlS QN Q8S QgD Qap.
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
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhDk(s t:state 64 F)ev rec tail root stack l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YqV(w2n op)=true ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->Good s ->YaI s ev rec tail ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ysp s ->Ysp t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(_&_&_&Logs).
destruct(xinv_extended_bank_byteQ(YeP s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(_&Del).
destruct(Ye1V s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End&Obs).
refine(YhDj s t ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Read Res H(proj1 End)Obs _).
intros b len Item;left;destruct Item as[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.
Lemma YhDl(en out:state 64 F)root stack ev rec tail l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ysw en op \/Ysj en op) ->eval en Yar=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(Yz,en)=(None,out) ->Good en ->YaI en ev rec tail ->YeW bs tx msg fence first en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Ysp en ->Ysp out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
change(w2n hp<=scratchStart)in Hi.
destruct(Yfdy en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yi7 ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YeqY en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YeqR en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgAS ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdL en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YE in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg1p en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
assert(Own:forall a,Yep en ev a ->memory out a=memory en a).
{ intros a A;destruct(Yzx en ev rec hp a(Yfg en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLJ ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YhDj en out ev rec tail root stack bs tx msg fence first hp Chain N Ps Old Read Res Hp(proj1 Wo)Obs _).
intros b len A;left;exact(YgUa en out ev rec Act Own b len A).
Qed.
Lemma YhDm(start head x y:state 64 F)j:mapped head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbr.driver_prefix head x ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YeW bs tx msg fence first x ->Good x ->evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j ->Ysp x ->~Ysp y ->QbiQ.log_pending(dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &R) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Yck head x P)).
destruct(YlL _ _ _(proj1 Mx)Run W)as[Finish|(pc&u&b&w&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(Yn6 bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(YhDh x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(YqV(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(YhDh u y End).
exact(YhDk(Ybg(YaX(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(YhJ(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
destruct(classic(YbE(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(Ysw en b \/Ysj en b)).
{ intro Short;apply Bad;apply(YhDh u y End).
exact(YhDl en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(YhJ(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
change(~Ysw en b/\~Ysj en b);tauto.
Qed.
End Bank.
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
Import Qbvo QbWZ QbiQ Qbvu Qbvs Qbvr Qnf Qbfw QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR Qbd Qb9 QN QgD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfY start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDn(codes:list N) (s t:S)j:Prop:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\~Ysj s b/\ List.In(w2n b)codes).
End Boundary.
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
Import Qjr QblP QbsH QblQ QblJ QblS QblV QblN Qb8T QbWa QbWZ Qbvs Qbvt QbRx Qbvr Qnf Qbfw Qbis Qbip Qbbp QC8 QbWV Qr2 QcM Qat QT Qfb Qan QaF FrameIterationWork QbU QaG Qah QyX QaE Qn2 QsP QQ Qbd Qac Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhDo input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Ysp s ->Ysp t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Old.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(Yh6J input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Et&Ct&_) &_&Obs).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YE in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YhDj s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Stt Obs _).
enough(H:Ygss s t bs tx msg fence first ev hp).
{ destruct H as(Del&Vector).
intros base len[D0|(q&c0&S0&Data&Size&Small&Heap&Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet&_).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(Ygt2 s ev l hp bs tx msg fence first t Slot _).
refine(YgtB s ev rec l hp bs tx msg fence first main sys t lower Ms(proj1 Live)Site Fetch Fr Gap(YcS s ev rec Live)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(Y9R start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++ [strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygt8 input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(Ygt6 input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time Init Journal Hit Eq At Here En Run Bound Hp).
- exact(Ygt5 input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem YhDp input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YeW bs tx msg fence first s ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>saved_log_left s op) ->YrY s t j(fun _ op=>Ygor s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(YhDh u t End).
refine(YhDo input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8a msg tx s en eq_refl Orders) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yn6 bs tx msg fence first s en eq_refl Ready) (YhDh x en eq_refl Edge)).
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
Import QyS Qbaz QbYm QbiO Qbvt Qbvr Qg6 Qbfw QOr QlQ Qd5 QaF QbR QU6 QwR QQ QbF Qbd Qwk QAk QJ QeK QN QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDq(s t:S)ev rec tail root stack bs tx msg fence first hp:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->YdL s t ev rec -> (forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->Ysp t.
Proof.
intros C N Pack Old Read Res H(Exec&Obs)Cells.
refine(YhDj s t ev rec tail root stack bs tx msg fence first hp C N Pack Old Read Res H(proj1 Exec)Obs _).
destruct(YaM _ _ _ N)as((Fr&_) &_).
intros b len A;left;exact(YgQl s t ev rec Fr(proj1 Pack)Cells b len A).
Qed.
Lemma YhDr input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s -> (w2n op=53 \/w2n op=86 \/w2n op=87) ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysp t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch;assert(Test:w2n op=53 \/exists c,w2n op=YGu c)by(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);destruct Test as[Code|(c&Code)];rewrite Code in Fetch.
- exact(YfKN input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- exact(YfJO c s t ev rec Fetch M Fr Gap(proj1 X)Call).
- intros a A _;exact(Ygny input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(Ygnx c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.
Lemma YhDs input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Yk0 op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysp t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
- exact(YUT input ctxt s0 k s t ev rec _ D Site(proj2(YgUh op Cases))Fetch M Fr Gap(proj1 X)Call).
- intros a A _;destruct(YgUh op Cases)as(Check&Price).
exact(YgUi input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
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
Import BBCopy Qbb8 Qbdd Q3h Qbaf QbiY QeD Qbvx Qbvs QbRx Qbvr Qnf QbYc Qbfw Qbig Qbbp QcM Qat QUt QT Qan QaF Qaa FrameIterationWork QbU QfI QaG QyX QaE Qn2 QsP Qbd Qai QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhDt input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in((op=49 \/op=63 \/op=59) \/ (op=60/\Yem s)) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->YeW bs tx msg fence first s ->Ysp s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Ysp t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Read Old Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read C Hp _ _).
- destruct Kind as[Kind|(-> &Copy)].
+destruct(Ygbe input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
+destruct(YgDW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_).
exact(conj(proj1 Xt)Obs).
- intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
destruct Kind as[Kind|(-> &Copy)].
{ exact(YgUx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YgUC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)).
Qed.
Theorem YhDu input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeW bs tx msg fence first x ->Yli x ->Ysp x ->~Ysp t ->YrY s t j(fun _ b=>YgoK s b) ->YrY s t j(fun _ b=>Ygoa s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:intro Kind;apply Bad;apply(YhDh u t End);refine(YhDt input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo D _ Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start x en eq_refl(N.le_sub_l _ _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live) (Yn6 _ _ _ _ _ x en eq_refl Read) (YhDh x en eq_refl Old)Fetch Call).
- now left.
- right;exact(conj Kind(proj1(Yry x en Fuel eq_refl))).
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
Import Qlt QLn QC9 Qbbt Qbvx Qbvs QbRx Qbvr Qnf QbYc Qbfw QbgW Qbik Qbh4 Qbbp Qbii QbbF Qbh7 QC8 QbWV QcM Qat QUt QT Qd3 QlQ Qan QaF Qaa FrameIterationWork QbU QfI QaG QyX QaE Qn2 QfJ QsP Qai QJ Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDv(x t:S)j(R:S->word 8->Prop)(test:N->Prop):let s:=dec_clock x in Ysp x ->~Ysp t ->YrY s t j(fun _ op=>R s op) -> (forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YR s Yz en ->R s op ->test(w2n op) ->eval en Yar=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->Ysp en ->Ysp u) ->YrY s t j(fun en op=>R s op/\~test(w2n op)).
Proof.
intros s Old Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YhDh u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(YhDh x en eq_refl Old)).
Qed.
Theorem YhDw input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Ysp s ->Ysp t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved Old.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YE in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUx ev rec a \/YeN ev rec a) ->Ye3 ev rec a ->cellP s ev rec a(memory s a) ->YfV s t tx msg/\YdL s t ev rec/\Yfk s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgV8 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(Ygl3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygl7 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_&Bank&_).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Saved C Hp Bank _).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x(or_intror(conj Cls(conj Unt(conj Rx Skip))))Hand Cell)))).
Qed.
Theorem YhDx input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeW bs tx msg fence first x ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>Ygod s op) ->YrY s t j(fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(YhDv x t j Ygod(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhDw input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)Old).
change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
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
Import BBCopy QbSq QbWa QbdO QbdP QbWZ QeD Qbvz Qbvt QbRx Qbvr Qnf Qbfw Qbip Qbbp Qbio QcM Qet Qcq FrameIterationWork QaG QbI QaE QQ QbF Qbd Qac QJ Qab QY QN QG Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhDy(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->Y7 x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>Ygol s op) ->YrY s t j(fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(YhDv x t j Ygol(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:Y7 en)by(change(Y7(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(Yry x en Fuel Eq))as Copy.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(YtZ start x en Eq Le Bank)as Bn.
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &Res) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YE in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvr en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH en ev)as Al.
destruct(YgCM start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
destruct Rt as(hp&_&_&_&H&_&Max&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(YgbA start en u root stack ev rec tail l(w2n op)_ _ bs tx msg fence first hp C H Max(proj1(proj1 Head)ev Ev)M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(YhDj en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old(Yn6 _ _ _ _ _ x en Eq Read)C H(proj1 St)Obs(YgbD en u ev rec l hp(proj2(proj2(proj2 X)))Origin)).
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
Import QZ6 QyS QbiV Qbb2 QbiX Qbvx Qbvr Qbfw QlQ Qd5 QaF QbR QQ QbF Qbd QJ QeK QN QG Qae QUS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDz input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s -> (w2n op=64 \/w2n op=92) ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->evaluate(Yz,s)=(None,t) ->Ysp t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(YUT input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap(proj1 X)Call).
- exact(YfS0 input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- intros a A _.
exact(YgoC input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N X Res Call a A).
- intros a A _.
exact(YgoD input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.
Lemma YhE0(s t:S)ev rec tail root stack bs tx msg fence first hp l op:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ysp s ->YeW bs tx msg fence first s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n hp<=scratchStart ->YdL s t ev rec ->YgoG s t ev rec op ->Ysp t.
Proof.
intros C N X Old Read Res H Max Bank(_&_&_&Low&Cells).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp C N(proj1(proj2 X))Old Read Res H Bank _).
intros a A _;exact(YgUp s t root stack ev rec tail l hp N X H Cells(fun x _ B=>Low x ltac:(lia))a A).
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
Import Ast.
Import QbiT QbiW QbiX QbWZ QbiQ Qbvx Qbvs Qbw1 Qbvr Qnf Qbfw Qbbp QcM Qfb Qd5 FrameIterationWork QbU QbR QaG QQ QWk QbF Qbd Qir QgA Qh3 QaA QpS Qlk QJ QN QG Qap Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhE1 input ctxt s0 k(x y:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->Y7 x ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j ->Ysp x ->~Ysp y ->QbiQ.log_pending(dec_clock x)y j ->YrY(dec_clock x)y j(fun _ b=>YgoI(dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad[Clean|(NC&pc&b&Pc&Fetch&Other)].
{ now left. }
pose proof(Yka _ _(dec_clock x)y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlL(dec_clock x)y j(proj1 M)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _(conj Call(conj End _))))).
{ exact(Yka _ _(dec_clock x)y j pc(proj1 M)(reached_root _ _)Step W NC Pc). }
assert(Fail:~Ysp u)by(intro Yes;exact(Bad(YhDh u y End Yes))).
pose proof(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(Yn6 bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhDh x en eq_refl Old)as Oe.
assert(C:YaI en ev rec tail)by exact(conj Ev(conj Cur(YhJ(dec_clock x)en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs)ev Ev)as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&Hp&_&Max&_) &_) &_).
assert(LoadOk:Ygo7(dec_clock x)b).
{ destruct Other as(I&E&Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(YhDr input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:Ygo9(dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(YhDs input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:YgoE(dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(YhDz input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;change(YE x ev)in Ev;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(YcS en ev rec(proj1 Xe))as Low.
refine(YhE0 en u ev rec tail root stack bs tx msg fence first hp l(w2w b)C Nest Xe Oe Re Res Hp Max _(YgoJ input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap(proj1 Xe)Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=YMA rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(YfLC en u ev rec Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
- exact(YfN9 input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
Qed.
End Qbw2.
Module Qbw3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb2 QbiY Qbb3 QbWZ QbiQ QgG QeD Qbw2 Qbvx Qbvs Qbvr Qnf Qbfw Qbgq Qbbp QcM Qaw Qfb Qd5 Qan QaF FrameIterationWork QbU QfI QbR QaG Qah Qm8 QQ QbF Qbd Qh3 QaA QpS QJ QlS QY QN Qar QG Qap Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhE2 input ctxt s0 k(x t:S)j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yli x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->Y7 x ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,dec_clock x)=(None,t) ->source_work YF YR(dec_clock x)=Some j ->Ysp x ->~Ysp t ->QbiQ.log_pending(dec_clock x)t j ->YrY(dec_clock x)t j(fun _ b=>YgoK(dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(YhE1 input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Pre&_).
destruct Mid as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ym8 en(w2n op)))as[Test|No].
2:{ destruct(YgDa en(w2n op)No(YgoL _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(Yry x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(Ygw x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(Yi3 x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(Yn6 bs tx msg fence first x en eq_refl Read)as Re.
pose proof(YhDh x en eq_refl Old)as Oe.
assert(C:YaI en ev rec tail)by exact(conj Ev(conj Cur(YhJ x en _ _ _ eq_refl Spill))).
destruct Bank as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&_) &_).
pose proof(YT4 start en M(Yab guestAst _ s0 D)Hit)as KR.
destruct(YgDX input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)as(_&Keys&Keep).
destruct(Ygkb input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
destruct(YgUr input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_&Cells).
apply Lost;apply(YhDh u t End).
refine(YhDq en u ev rec tail root stack bs tx msg fence first hp C Nest(proj1(proj2 Xen))Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(YgUp en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(YKS en ev rec hp a(Yfg en ev rec Full)Fr Ptr A Fit)as(base&len&R&Cw).
destruct Cen as(owns&_&Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YA in Cw;apply Keep;lia.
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
Import Ast HostMemory.
Import BBCopy QeD Qy7 Qbvx Qbvz QbRx Qbvr Qnf QbYc Qbfw Qbik Qbbp Qbim Qpu QbaT QbaU QC8 QbWV QcM Qat QT QZy Qcq FrameIterationWork QaG QaE Qn2 QQ Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhE3 input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>saved_self_left s op) ->YrY s t j(fun _ op=>Ygoi s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(YhDv x t j saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep)as(((H&Xs) &Chain) &_).
destruct(YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(Yry x en Fuel Eq))as Copy.
pose proof(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Here.
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs en ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(YhDq en u ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old(Yn6 _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(YgDj input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call))_).
intros z Own High.
destruct(YFq en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgTw input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qbw4.
Module Qbw5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlT Qag QU Qav Qcl QaF Qmw QdX Qpj Qaqv QaA QN QoB Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhE4 {F}(s t:state 64 F):code s=Yi ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ybpg(globals s) ->Ybpg(globals t).
Proof.
intros C Fetch Run Order.
destruct(YaD YF Yz s)as(k&W).
set(en:=YaY s(n2w 85)).
assert(Op:Ya en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>Ydxv en z(n2w 85)r C Op eq_refl Order)as Cursor.
destruct(YgS s t _ k C Fetch Run W)as(z&j&J& [(rv&Body& -> &_)|(exn&h&Body&Error&_)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec&Cur&Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
assert(Cz:code caught=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site YD9 neutral YwF=true/\check_live false YwF=true/\Yq2 YwF)by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex&Live&Safe).
exists rec;split.
+rewrite(Yap _ _(proj2 active_writer_table)(YwF,caught)Cz eq_refl _ _ Error);exact Cur.
+exact(Y0O YwF caught t(w2n rec)None Cz Ex Live Safe Ord Error I).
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
Import QbZf Qbw5 QZ Qd3 Qgi QaF Qaa Q5P Qao QaG QbI QfJ Qbd Qpj Qcp Qbv QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YhE5 {F}(s t:state 64 F)ev rec:=forall a,YL3 ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->Ye3 ev rec a ->memory t a=memory s a.
Theorem YhE6 {F}(s t:state 64 F)ev rec l:code s=Yi ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->Yad s ev ->Ya6 t ev rec ->YhE5 s t ev rec -> (forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Yg4D(w2n fp)(globals t)) ->Yd9 s t ev rec/\placeP t ev rec l/\Yad t ev.
Proof.
intros C Fetch Run Fr Gap((St&Bank&Record) &Pl&Log)Buf Stack Watch Mono.
pose proof St as(E&R&_&b&sp&cap&fp&top&B&_&K&_&_&_&_&T&Fp&_&Ord&_).
destruct Bank as(base&size&ptr&B0&K0&T0&Top&Apart).
rewrite T in T0;injection T0 as<-;rewrite B in B0;injection B0 as<-;rewrite K in K0;injection K0 as<-.
assert(Order:Ybpg(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(YhE4 s t C Fetch Run Order)as(r&Cr&f&p&Fp' &Ptr&_&Limit).
pose proof Stack as(Et&Rt&_);rewrite Rt in Cr;injection Cr as<-.
destruct Record as(e&r&A&Cur&_&Low&_&Saved).
unfold YE in E,A;rewrite E in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yd9 s t ev rec).
{ intros a(H&D).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i&I& ->)|Large];[rewrite Yo by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;rewrite Yo in Band by lia;lia. }
assert(Keep:forall i,List.In i[8;24;32;40;88;232] ->Yj t ev i=Yj s ev i).
{ intros i I;cbn[List.In]in I;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yo;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]];intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Yo in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+split;[exact Stack|split].
*exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
*exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]. }
unfold Yj,Y8 in*;rewrite !Link by lia;exact Saved.
+split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w&Fw&Rest);destruct(Mono w Fw)as(w' &Fw' &Le).
exists w';split;[exact Fw'|].
unfold Yj in Keep;unfold Y8 in*;rewrite !Keep by(cbn;auto 8);lia.
Qed.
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
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qbw6 QUt Qaa Qao Qbd Qwk QgR QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Lemma store_scratch {F}(s t:state 64 F)ev rec hp:YCZ s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=scratchStart ->YhE5 s t ev rec ->forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;lia).
assert(Band:w2n rec+104<=w2n x/\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(Yzx s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qbw7.
Module Qbw8.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbkL Qbhn Qbkf QbaP Qy7 Qzw QbhK Qbfw QbZf QC8 Qbw6 Qbw7 Qr2 Qat QT QZy Qgi Qd5 Qan Qy9 Qcq QaF Qaa Q5P QfI QaG QbI QaE Qn2 QfJ QQ QbF Qwk Qai Qcp Qaf Qaq QJ QaW Qeq QeK QY QN QG Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhE7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ygg s tx ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yd9 s t ev rec/\placeP t ev rec l/\Yad t ev/\ (forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YL3 ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t/\Ya6 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(Ygrj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
- destruct(Ygr7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt&Stack).
assert(Watch:YhE5 s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(YgTs input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(Ygmq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Yg4D(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(YaP _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(Yg4K s t(w2n fp)lower None Code _ Call Logic.I ltac:(lia)_).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start x p lower M Base U P Al(QY.reached_trans _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(YhE6 s t ev rec l Code Fetch Call Fr Gap(conj(proj1 X)(proj2(proj2 X)))Buf Stack Watch Mono)as(Obs&Place&Buffer).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp(Yfg s ev rec(proj1(proj1(proj2 X))))Fr Gap Hp Limit Watch).
Qed.
End Qbw8.
Module Qbw9.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYm QeD Qbvz Qbvt QbRx Qbvr Qnf Qzw Qbfw Qt4 Qbbp Qbim Qbio QC8 QbWV Qbw8 QcM Qat QT QZy Qan Qy9 FrameIterationWork QaG QaE Qn2 QQ Qai QJ QY QN QG Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhE8 input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>Ygoi s op) ->YrY s t j(fun _ op=>Ygol s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(YhDv x t j Ygoi(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
pose proof(YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(Yn6 bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix& (child&rr&a&b&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
pose proof St as(E' &_);pose proof(proj1 Se)as Ee.
unfold YE in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as<-;injection Ee as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
rewrite<-(f_equal globals Eq:globals en=globals s)in Key.
destruct(YhE7 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time N X(C ev rec tail Chain) (proj1(Yry x en Fuel Eq))J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)Key(proj1(proj2 Target)) (proj2(proj2(proj1 Ix)))Older Above Stop Target(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)Buf)as(Obs&Place&Buffer&Hot).
refine(YhDj en u ev rec tail root stack bs tx msg fence first hp Chain N(proj1(proj2 X))Old Target(C ev rec tail Chain)Hp(proj1(proj1 Place))Obs _).
intros base len A;left;exact(YgQl en u ev rec Fr(proj1(proj1(proj2 X)))Hot base len A).
Qed.
End Qbw9.
Module QbwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlt QeD Qy7 Qbvx Qbvz QbRx Qbvr Qnf QbYc Qbfw QbgW Qbig Qbdi Qbbp Qbii Qbh2 QC8 QbWV QbmC QcM Qat QUt QZ QT Qaw QZy QlQ Qcq QaF Qaa FrameIterationWork QfI QaG Qah QaE Qn2 QQ Qbd Qai QJ Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhE9 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Ysp s ->Ysp t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdL s t ev rec/\Yfk s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YA9 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUx ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygl0 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YK2 s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
refine(YhDq s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read(Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(Watch 72(or_introl eq_refl)))_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(Yguq input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell))).
Qed.
Theorem YhEA input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->YeW bs tx msg fence first x ->Ysp x ->~Ysp t ->YrY s t j(fun _ op=>Ygoa s op) ->YrY s t j(fun _ op=>Ygod s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(YhDv x t j Ygoa(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhE9 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 _ _ _ _ _ x en Eq Read)Old).
- change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End QbwA.
Module QbwB.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbWZ QbiQ QeD Qbvy Qbw0 Qbw3 Qbvz Qbw4 Qbw9 QbwA Qbvr Qnf Qzw Qbfw Qbip Qbbp QC8 QcM Qat QT QZy Qan Qy9 FrameIterationWork QaE Qn2 QQ Qac Qai QaA QJ QY QN QG Qap Qay Qd2 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEB input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysp x ->~Ysp t ->Y7 x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j ->QbiQ.log_pending s t j ->YrY s t j(fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(YhDy start x t bs pl rows n bo arr tx log buf address msg fence first lo j M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(YhE8 input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(YhE3 input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(YhDx input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time ltac:(lia)Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(YhEA input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(YhDu input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j D Sys At U P Time ltac:(lia)B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(YhE2 input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End QbwB.
Module QbwC.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbvU QbWa QbWZ QbiQ QeD Qbvv Qbvw QbwB QbRx Qbvr Qnf Qe5 Qzw Qbfw QC8 QbWV QcM Qat QT QZy Qan Qy9 FrameIterationWork QaE Qn2 QQ Qai QaA QJ QN QG Qap Qay Qd2 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhEC input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysp x ->~Ysp t ->Y7 x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j ->Yfh bs pl rows n bo arr tx log builder msg fence first(dec_clock t) ->QbiQ.log_pending s t j ->YhDn YhCw s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(YhEB input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(YhDp input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys At U P Time ltac:(lia) (Yn6 bs tx msg fence first x s eq_refl Ready) (proj1(proj2 Before)) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)B After(YjF _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout)Post(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep) (YtZ _ x s eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)Joint Edge Bad Mid)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|].
destruct Pending as[Finish|(NC&_)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter&Accounts) &Ext) &Store) &Self) &LoadNo) &Sstore) &Logs) &Kill).
destruct Filter as(AfterMem&Bytes).
destruct AfterMem as((((Bytes0&NotEarly&Short&_) &_) &_) &_).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold YfP in Bytes;cbn[List.In]in Bytes.
unfold YhCw;cbn[List.In];lia.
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
Import QbWc Qjv QbWV QT QU QcX Qcn FrameIterationWork Qa5 QbU Qcs Qbr QaR QQ QaI Qb8 Qac QaA QaB Qbpu QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma YhED {F}(head a b:state 64 F):Qbr.driver_prefix head a ->Qbr.driver_prefix head b ->clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,Qbr.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(Ye8 x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y(IH ltac:(lia))Pr On ltac:(unfold C;lia)Step). }
exact(YgL4 head C a b(Trace a A(N.le_refl _))B(fun _=>eq_refl)ltac:(lia) (eq_sym Eq)).
Qed.
Lemma YhEE {F}(s t mid:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->evaluate(Ye2,YaX s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->YbE s t k.
Proof.
intros C E W Sel Done.
destruct(YahQ _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YQv _ _ _ _ _ Body B)as(mid0&j&h&Select&J&Finish&H& ->).
change(evaluate(Ye2,YaX s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct(YahR _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- destruct(YTW _ _ Call)as(byte&Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)u n C Call N).
unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
Theorem YhEF {F}(head mid b:state 64 F):mapped head ->reached driver head Ybq mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,b) ->YZ0 head mid b ->exists x z j,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,z) /\Yan Yaq z=true/\ clock z=clock b/\Yl b=Yl z/\ source_work YF YR(dec_clock x)=Some j/\YbE(dec_clock x)z j.
Proof.
intros M Hit Done Run(pre&next&Pr&Enter&Iter&Next&_&_&Tick&_).
destruct(Yh2J head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcU(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ye2 Ybq)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Ye2,?st)]=>change(evaluate(Ye2,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaD YF YR(dec_clock x))as(j&W).
assert(Ident:z=next)by exact(YhED head z next(prefix_next head x z Past On Step) (prefix_next head pre next Pr Enter Iter)Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _(conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(YhEE(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Step W Sel Done).
Qed.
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
Import Qbpt Qbps Qbvv Qjv QT QU Qbc Qar2 QaF Qcn FrameIterationWork Qa5 QbU Qam QaX Qbr QaR QaI Qb8 QaA Qb9 Qaf QJ Qab QahZ QbG QY QN QG Qap QbHk Q1u.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma YhEG {F}(u x:state 64 F):follows_route dispatch_edges YR u Yz x ->exists pc,eval u(Ybb(strlit "ev")0)=Some pc/\x=Ybg(YaX u)pc.
Proof.
intros R.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=YaX u).
{ exact(Yh2A _ _ _ A). }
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
Lemma YhEH {F}(u x y z:state 64 F)j:follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->~YbE u z j.
Proof.
intros Path Code Call(mid&t&r&Step&Done&_).
destruct(Yh2B u x y Path Code Call)as(v&Sel&Frame&T&Keys).
rewrite Step in Sel;injection Sel as<-.
unfold Ya in Done;rewrite(Keys _(or_introl eq_refl))in Done.
pose proof(YaT u(strlit "done")(n2w 0))as Off.
unfold Ya in Off;unfold YaX in Done;rewrite Off in Done;discriminate Done.
Qed.
Import SourceSemantics.
  Theorem YhEI(start sys head a b:state 64 HostMemory.HostMemory) (op:word 8)codes:code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->YZ0 head a b ->List.In(w2n op)codes ->~Ye5 a op ->exists x y j,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ clock y=clock b/\Yl b=Yl y/\ source_work YF YR(dec_clock x)=Some j/\ YhDn codes(dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run(pre&next&_&_&_&Next&_&_&Tick&_)I Price.
destruct(YdXG _ _ _ _ system_body start sys a dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&Seen&R).
destruct(YfdP start sys iter C Base Seen)as(h&x&Visit&Past&On&Eq).
assert(h=head)by(exact(YXt sys h head(YJ _ _ C _ _ Base)Visit Hd)).
subst h iter.
pose proof(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Base(reached_trans _ _ _ _ _ _ Hd At)))as Code.
destruct(Yh2C _ a b R Code Run)as(y&Step&Frame&T&Guard).
destruct(YaD YF YR(dec_clock x))as(j&W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _(conj T(conj(eq_sym Frame)(conj W _))))))).
- destruct(Ye8 next Next)as(v&_&_&Pos).
unfold Yan in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)Yaq)with(eval x Yaq).
rewrite(proj2(N.eqb_neq _ _)Pos).
destruct(Ye8 x ltac:(exact On))as(w&G&NW&_).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(YhEH _ _ _ _ j R Code Run)|].
destruct(YhEG _ _ R)as(pc&Pc& ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _(conj _ I)))).
+intro Early;apply Price;right;left;exact Early.
+intro Short;apply Price;right;right;exact Short.
Qed.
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
Import Qhr QbwD QbwE Qbvv Qbux Qjv Qat QT FrameIterationWork Qa5 Qbr QaR QQ QaI Qbd Qe8 QaA Qb9 QJ QN QG Qap.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmJ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>YeT x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (Yuv(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEJ(start sys head:S)cut codes:let main:=Yh guestFn_process_unchecked_system_transaction in code start=Yi ->mapped head ->reached QG.entry_call start main sys ->reached main sys driver head -> (forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->clock y=cut ->source_work YF YR(dec_clock x)=Some j ->YhDn codes(dec_clock x)y j ->RH y) ->YhCB bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(YhEF head a b Mh Hit Done Run Origin)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Clean).
exact(Y39 bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work(or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~Ye5 a op ->RH b).
{ intro Price.
destruct(YhEI start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)as(x&y&j&Pr&On&Step&Next&Time&Frame&Work&Case).
exact(Y39 bs pl rows n bo arr tx log builder msg fence first y b Frame(Read x y j Pr On Step Next(eq_trans Time End)Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End QbwF.
Module QbwG.
Import Qbit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvv Qjv QT Qcn FrameIterationWork Qa5 QbU QaX Qbr QaR QaI QaA Qb9 QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Import Qbis Qbbp Qcn QbbO Qb9 QwR QEy QQ QgD QbvU Qlk Qbc2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEK(s t:S)j:mapped s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j ->YhDn YhCw s t j ->YbE s t j \/YVL s t.
Proof.
intros M Run W[Finish|(NC&pc&op&Pc&Fetch&NE&NS&Bytes)];[now left|right].
destruct(YlL s t j(proj1 M)Run W)as[Finish|(q&u&byte&k&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=Ybg(YaX s)pc)in*.
assert(Early:~Ysw en op)by exact NE.
assert(Short:~Ysj en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold YhCw in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YGu YMk]in*;lia).
exact(Ygov op Launch Test).
Qed.
End QbwG.
Module QbwH.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QZ Qgi Qhv FrameIterationWork Qa5 Qbr QaR QbF QAk Qa3.
Import Qbvq Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhEL(s:S):Prop:=forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.
Lemma YhEM(s t:S):Yx t=Yx s ->YhEL s ->YhEL t.
Proof.
intros Eq Old;unfold YhEL,saved_mark,Yj.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.
Lemma YhEN(entry final t:S)child cr sp prev:w2n cr+104<=w2n child ->w2n sp<=w2n prev ->Yj entry cr 48=panSem.Word sp ->Yj entry cr 8=panSem.Word prev ->FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->Yd9 entry final child cr ->Yx t=Yx final ->YhEL t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(YhEM final t Back).
intros r R;rewrite C in R;injection R as<-;right.
change(w2n(theWord(Yj final cr 48))<=w2n(theWord(Yj final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->Yj final cr i=Yj entry cr i).
{ intros i B D;exact(Obs _(Y6W child cr cr i Gap(or_introl eq_refl)B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End QbwH.
Module QbwI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QD2 Q2b QlS QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Definition YhEO {F}(s:state 64 F)ev:Prop:=forall top,Yn s top ->forall b len,YeP s ev b len ->24<=len/\w2n b+len<=w2n top.
Lemma YhEP {F}(s:state 64 F)ev tab k n o c size stride:Yj s ev 136=panSem.Word tab ->YnC s tab k n o c size stride ->YhEO s ev.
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
End QbwI.
Module QbwJ.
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
Import Qbvr QbwI QAk QfI QlS QZ QD2 QDs QT QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhEQ(s:state 64 HostMemory)ev rec tail:packets_ordered s((ev,rec)::tail) ->YcC s ev rec ->Yzu s tail ->Yf8J s ev tail.
Proof.
intros(_&Order) (tab&ok&on&oo&oc&size&stride&Pub&R& (Lo&ON&NK&KT&_) &_)Tl tab0 st Tab St Sm p r b len I Rel a(Base&Bound).
rewrite Pub in Tab;injection Tab as<-.
destruct(Yf8I _ _ _ _ _ _ _ _ R)as(S8&SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst st.
destruct(Tl p r I)as(d&k&n&o&c&z&w&Pd&Rd&_).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (hp&Hp&_&Limit) &_).
pose proof(YhEP s p d k n o c z w Pd Rd hp Hp b len Rel)as(_&End).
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
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold YtY;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
assert(Seg:YeP s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
pose proof(Order _ _(or_introl Seg)p r I b len(or_introl Rel))as Earlier.
unfold YtY;repeat split;left;lia.
Qed.
End QbwJ.
Module QbwK.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QX2 Qkx Qbrt QbWc Qbvr QbwJ QZ Qhv QfI QbR QaG QbF2 QbF QAk QbE2 Q3U QeK Qa3 QiA.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Definition YhER(t:S)ev rec:=exists l,YDI t ev rec l/\Yj t ev 88=panSem.Word l.
Lemma YhES(start s t:S)ev rec tail root stack bs tx msg fence first:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yml s t ev rec ->YUU start t ->Ysp t ->YuS t ev rec tail ->parked_packets t tail ->Ycx t bs tx msg fence first((ev,rec)::tail) ->YhER t ev rec -> (~YE t ev ->~YIx t/\ forall c r,YE t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YcC t c r/\YhER t c r) ->Yv6 start t bs tx msg fence first/\ forall c r frames,YaI t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N(Obs&_&Route)Bank Order(Fp&Tl&Sep)Park Res Parent Child.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&m&Et&Ct&_&_&Below&NZ&Link&_)].
- destruct Parent as(l&Place&Slot).
split.
+exact(YfWX start t ev rec tail l bs tx msg fence first Bank(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+intros c r frames(E&R&Chain).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;now left.
- assert(Diff:~YE t ev).
{ unfold YE in*;intro E;rewrite Et in E;injection E as<-.
destruct(YaM _ _ _ N)as((_&Gap&_) &_);lia. }
destruct(Child Diff)as(Empty&Ready).
destruct(Ready child fresh Et Ct)as(Full&l&Place&Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaI t child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(Yf89 t ev rec tail Fp Tl)as All.
split.
+refine(YfWX start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All(YhEQ t child fresh _(proj1(Order _ _ _ Ct0))Full All)Place Slot(conj Parent(conj Sep Park))).
destruct Res as(owns&T&Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
*injection Pair as<- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
*exact(Kept p r I b len Rel).
+intros c r frames(E&R&Chain).
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t child fresh _ Ch _ Chain)as Eq;injection Eq as<-;now right.
Qed.
End QbwK.
Module QbwL.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QnD Qbvr QbRv Qgi Qhv Qaa FrameIterationWork Qa5 QbR QaG Qbr QaR QbF QAk Qab Qa3 QiA Qru.
Import Qbrt QbWc QbYm Qwk Qbvq.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbvs.
Import Parameters.
  Lemma YhET(s t:S)ev rec tail root stack:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Ysp s ->Yml s t ev rec -> (forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YE t ev ->~YIx t/\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->Ysp t.
Proof.
intros C N Pack Old(Obs&_&Route)Cells Fresh.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YgQl s t ev rec Fr(proj1 Pack)Cells)as Parent.
destruct Route as[(Et&Ct&_)|(child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- intros e top rest(E&R&Chain).
destruct(YaM _ _ _ N)as(((_&Roof&_) &_&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(YhDW s t ev rec tail root stack N Obs(proj2(Old ev rec tail C)))].
apply(YhDZ s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
+injection Pair as<- <-;exact Parent.
+destruct(Ymt _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y3U s t ev p r High Fp Above(Full p r I)).
- assert(Diff:~YE t ev).
{ unfold YE in*;intro E;rewrite Et in E;injection E as<-;lia. }
refine(YhDd s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct(proj2(Fresh Diff)fresh Ct)NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+exists child;split;[exact Et|left;exists b,len;exact Alloc].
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
Import Parameters.
Import Qbrt QT QU QfX Qgi QtQ Qet QaF Qaa Qao QaG QfE QQ Qbd QaA QJ Qab Qa9B QgM QN QJV Qap Qf0 QbwH QbwK Qa6 QZ QC1 QbF.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbru QbWc QbwL Qbvr Qbvs QAk QbAh QfI Qae Qwk QbF QbR.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbZ.
Definition Y61(t:S)ev rec:=YhER t ev rec/\ (YE t ev ->YaB t ev rec) /\ (~YE t ev ->forall base stack tail,nested_frames base stack((ev,rec)::tail) ->YfDb(memory t)ev rec tail=true).
Definition Y3m(a y:S)ev:=forall p,Yep a ev p ->scratchStart<=w2n p ->memory y p=memory a p.
Definition YhEU(s t:S)ev rec:=Yml s t ev rec/\ Y61 t ev rec/\ Y3m s t ev/\ (~YE t ev ->~YIx t).
Definition YhEV(s t:S):Prop:=Ysp t/\ forall ev rec tail,YaI s ev rec tail ->YhEU s t ev rec.
Theorem YhEW op main(start a out:S)ev rec tail root stack hp:YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YuS a ev rec tail ->Ysp a ->Yn a hp ->scratchStart<=w2n rec ->List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Yml a y ev rec/\Y61 y ev rec/\Y3m a y ev/\(~YE y ev ->~YIx y/\YhEL y)) -> (forall h y exn,reached main start(Yh(Yax op))h ->Yl h=Yl a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->YrT a y ev rec/\Y61 y ev rec/\Y3m a y ev) ->evaluate(Yz,a)=(None,out) ->Ysp out/\YhEU a out ev rec.
Proof.
intros C N Pack Old Hp Low Kind Site Fetch M Fe Gap Success Failed Call.
enough(Aux:Y61 out ev rec/\Y3m a out ev/\ (~YE out ev ->~YIx out/\YhEL out)).
{ destruct Aux as(Placed&Aux).
pose proof(Yh5b op main start a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R)) (fun h y ex V E R=>proj1(Failed h y ex V E R))Call)as Meter.
exact(conj(YhET a out ev rec tail root stack C N Pack Old Meter(proj1 Aux) (proj2 Aux)) (conj Meter(conj Placed(conj(proj1 Aux)(fun Lost=>proj1(proj2 Aux Lost)))))). }
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbMW op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNN op Valid))as Fn.
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAG main start en z op _ _ rv(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Y61(Yl z)ev rec/\Y3m a(Yl z)ev/\ (~YE(Yl z)ev ->~YIx(Yl z) /\YhEL(Yl z))).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
- destruct(YAF main start en z op _ _ exn(Yh5a op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YrT a z ev rec/\Y61 z ev rec/\Y3m a z ev).
{ change(YrT a(Yl z)ev rec/\Y61(Yl z)ev rec/\Y3m a(Yl z)ev).
rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Bad& ((l&Pl&Slot) &Still&_) &Keep).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoS entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Y61(Yl out)ev rec/\Y3m a(Yl out)ev/\ (~YE(Yl out)ev ->~YIx(Yl out) /\YhEL(Yl out))).
rewrite End;split.
{ change(Y61 u ev rec).
split.
2:{ split.
2:{ intro No;apply False_ind;apply No;unfold YE;rewrite Keys by(now left);exact Ez. }
intros _;exact(Y9G entry u ev rec err v Mz Fe Gap(Still Ez)Arg Exec). }
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Ydy in SameAddr;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap). }
split.
+intros p Own High;rewrite<-(Keep p Own High);apply Words.
exact(Yf8V a ev rec hp p(Yfg a ev rec(proj1 Pack))Fe Hp Low Own).
+intros No;exfalso;apply No;change(YE u ev);unfold YE.
rewrite Keys by(now left);exact Ez.
Qed.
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
Import QnS Qbrz Qbsl QoD QbWZ QeD QQx Qzw Qbtk QbuH Qbfw QC8 QcM Qat QT Qan QaF FrameIterationWork Qa5 QbU QaG Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qac Qai QJ Qab QY QN QG Qay Qas.
Import Qbur Qbus Qbg1 QbWV QzQ Qbu5 QZZ Qbuq QfE Qnf QbI Qet Qbut QbwM QbWc Qbvs Qbvr QbbO QbR QbF QAk Qd5 Qfb Qh3 QbwH QbwK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhEX lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y7 x ->Yli x ->Ysp x ->YVL(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybg(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yl en=Yl x ->List.In(w2n b)[240;241;242;244;245;250] ->YaI x ev rec tail ->Yad x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yl h=Yl en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y61 z ev rec/\Y3m en z ev/\(~YE z ev ->~YIx z/\YhEL z)) ->YhEV x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Old(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YE in E,A;rewrite E in A;injection A as<-.
assert(C:YaI x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(Ygw x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path(Yck head x Pr)))).
enough(Facts:Ysp u/\YhEU en u ev rec).
{ split;[exact(YhDh u y End(proj1 Facts))|].
intros e2 r2 rest(E2&R2&_).
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
change(YhEU(Yl x)(Yl y)ev rec);rewrite End;exact(proj2 Facts). }
refine(YhEW(w2n b)Yz en en u ev rec tail root stack hp(conj E(conj R(YhJ x en ev rec _ eq_refl Spill)))Nest(proj1(proj2 Xe)) (YhDh x en eq_refl Old)Hp(YcS x ev rec Live)Bytes(reached_root _ _)Fetch Mx Fr Gap _ _ Call).
all:intros h z v Hit H Body;pose proof(YhC0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out;pose proof(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body)as Keep.
- exact(conj Out(Keep(or_introl(ex_intro _ v eq_refl)))).
- destruct(Keep(or_intror(ex_intro _ v eq_refl)))as(Pl&Hot&_).
exact(conj(Out eq_refl)(conj Pl Hot)).
Qed.
End Cleanup.
End QbwN.
Module QbwO.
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
Import Qbk9 Qbc2 QbWZ Qnf QbWX Qbfv QbbO QJN Qbm8 Qbbk Qbbl QC8 QbmA QbmO Qbm9 Qbmk QZ QfI QbR QaG QQ Q3U QeK Qa3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhEY(s t:S)p:Prop:=Yj t p 88<>Yj s p 88 \/Yj t p 136<>Yj s p 136 \/ (exists tab i,Yj s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i) \/ (exists l i,Yj s p 88=panSem.Word l/\List.In i[0;16] /\Yj t l i<>Yj s l i).
Lemma YhEZ(s t:S)p prev bs pl tx msg fence first:Ycx s bs tx msg fence first[(p,prev)] ->YcC s p prev ->Ykp s bs tx msg fence first p ->~YKe s p msg -> (YgKr t p msg ->cache_step s t pl bs msg) ->YKe t p msg ->YhEY s t p.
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
refine(Ygqk s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc(fun C=>Clear(or_introl C))Carry New _ Conflict).
intros b len[Seg|(l&cap&Sl&Data&Size&Rest)].
+left;exact(YC2 s t p tab b len Name T D Seg).
+right;exists l,cap;rewrite L in Sl;rewrite V in Data,Size by(cbn;auto);auto.
- rewrite L in Sl;rewrite V in Tiny by(cbn;auto);apply Clear;right;exists l;auto.
Qed.
Definition YhEa(s t:S)pl bs p:Prop:=YgvG s t pl bs \/YhEY s t p \/ (~YE s p/\forall r,~Yyi s r p).
Theorem YhEb start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb p:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YxN s msg ->YKe t p msg ->YhEa s t pl bs p.
Proof.
intros EqWs Cs(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read((Logs&_) &Clean&Capacity)Clear Loss.
destruct(classic(YgvG s t pl bs))as[Change|No];[now left|right].
assert(Step:YgKr t p msg ->cache_step s t pl bs msg).
{ intros(w&next&_&_&_&_&New&_).
destruct Cs as(ws&item&_&_&PW&Placed&Loc& (Cache&_) &_).
pose proof Cache as(hp&Ptr&_&_&_&K& (_&At) &_&Base&_).
pose proof New as(_&_&_&_&_&Kw&_).
rewrite EqWs,K in Kw;injection Kw as<-.
destruct Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
unfold Yj in At;rewrite Id in At;injection At as ->.
assert(Same:item=next).
{ apply(descriptor_same s t ws item next Cache New).
intro Ch;apply No;exists ws,item;auto 8. }
subst next;exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
assert(C:YaI s e top tail)by exact(conj Act(conj Cur Spill)).
destruct(Full e top tail C)as((l&_& (Active&Tf&_) &_) &_).
destruct(Chain e top tail C)as(owns&T&R).
destruct(classic(YE s p))as[A|Not].
- left;unfold YE in Act,A;rewrite Act in A;injection A as<-.
refine(YhEZ s t e top bs pl tx msg fence first _ Active(Logs e Act)_ Step Loss).
+exists owns;split;[exact T|];intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=top);now left.
+intros[Bad|(v&V&Tiny)];[exact(Clean e Act Bad)|].
destruct Active as(_&_&_&_&_&_&_&_&_&_& (u&d&_&_&Sl& (D&_) &_) &_).
rewrite V in Sl;injection Sl as<-;exact(Capacity e Act v d V D Tiny).
- destruct(classic(exists r,Yyi s r p))as[(r&Park)|None].
2:{ right;split;[exact Not|intros r H;apply None;now exists r]. }
left;pose proof Park as(ev&rec&fs& (A&B&Ch) &Edge).
unfold YE in Act;rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Ymq s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(YgWF root stack e top fs r p N Edge)as(prev&I&_).
refine(YhEZ s t p prev bs pl tx msg fence first _(Tf p prev I) (proj2(proj2(proj1(Read r p Park)))) (Clear r p Park)Step Loss).
exists owns;split;[exact T|];intros q v[E|[]];injection E as<- <-;apply R with(r:=prev);now right.
Qed.
Lemma YhEc(start a y:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r0 p:mapped a ->YVL(dec_clock a)y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yv6 start a bs tx msg fence first ->YVK bs tx msg fence first a ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW a bs pl rows n bo arr tx log buf address msg fence first lo ->YxN a msg ->Yyi y r0 p ->YKe y p msg ->YyT(dec_clock a)y(fun _ h t _=>Yyi t r0 p/\YKe t p msg/\YYS h t pl bs msg r0 p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa a t pl bs p).
Proof.
intros M Launch Post Res Saved Cs Good Clear Edge Loss.
destruct(Ygvu start a y bs pl rows n bo arr tx log buf address msg fence first lo r0 p M Launch Post Res Saved Clear Edge Loss)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr& (Park&Damage&Writer&Eq) &Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj(conj Park(conj Damage(conj Writer(conj Eq _))))Suffix))))))))).
refine(YhEb start a t bs pl rows n bo arr tx log buf address msg fence first lo kb p _ Cs Res Saved Good Clear Damage).
rewrite Eq,(f_equal globals En:globals h=globals a);reflexivity.
Qed.
End QbwO.
Module QbwP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD QbwO Qbbk Qbbl QbmO QbdV QZ Qaa Qao QfI QbR QbF Qa3 Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhEd(s t:S)p:Prop:=Yj t p 136<>Yj s p 136 \/exists tab i,Yj s p 136=panSem.Word tab/\List.In i[32;40;48;80] /\Yj t tab i<>Yj s tab i.
Lemma YhEe(s t:S)ev p prev:YpO s t ev ->YH p ->w2n ev+280<=w2n prev ->YcC s p prev ->~YhEY s t p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_).
specialize(Above l L).
change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H Bound;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros[Bad|[Bad|[(u&i&U&I&Bad)|(u&i&U&I&Bad)]]].
- apply Bad;apply High;lia.
- apply Bad;apply High;lia.
- rewrite Tab in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
- rewrite L in U;injection U as<-;apply Bad;apply High;cbn in I;lia.
Qed.
Lemma YhEf(s t:S)ev rec tail root stack child next r p pl bs:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->YaI t child next((ev,rec)::tail) ->YBJ s t ev rec ->Yyi t r p ->YhEa s t pl bs p ->YgvG s t pl bs \/ (r=next/\p=ev/\YhEd s t ev).
Proof.
intros C N Full(Act&Cur&Spill) (Hi&_&Log&Slots) (ch&cr&rest& (A&B&Sp) &Edge) [Cache|Damage];[now left|right].
rewrite Act in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Ymq t child next _ Spill _ Sp)as Same;injection Same as<-.
destruct Edge as[Eq|Older].
- injection Eq as<- <-;split;[reflexivity|split;[reflexivity|]].
destruct Damage as[[Bad|[Tab|[Cell|(l&i&L&I&Lost)]]]|(No&_)].
+exfalso;apply Bad;apply Slots;now left.
+now left.
+now right.
+exfalso;apply Lost;apply(Log l L);cbn in I;lia.
+exact(False_rect _(No(proj1 C))).
- exfalso;destruct Damage as[Change|(_&No)].
+destruct(YgWF root stack ev rec tail r p N Older)as(prev&I&_).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap&Fr).
exact(YhEe s t ev p prev Hi Fr Gap(Full p prev I)Change).
+apply(No r);exists ev,rec,tail;auto.
Qed.
End QbwP.
Module QbwQ.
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
Import Qbdo QbdY Qbdm QZ Ql5 Qa2 QbZ Qcq Qc1 Qaa QbL Qao QaG Q2m QuB QQ Qjq QgE QpT Qac Qbn Qqr Qjz QJ Qab Qaj Qjm Qk6 QY QN QG Qld QTU Qas QbwH QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEg input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ymy s ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhEL t/\~YE t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjS ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YgbV s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(Q:YiO entry msg).
{ exact(YdD2 site entry msg(w2n msg)Room(N.le_refl _)(YA3 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgcE input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhEN entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YE in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yo in H by lia;lia.
Qed.
Lemma YhEh input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ymy s ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Quiet Run.
exact(proj2(proj2(YhEg input ctxt s0 k s t ev rec D Root Ms Ga Fr0 Gap0 Stack Quiet Run))).
Qed.
End QbwQ.
Module QbwR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbYc QbwP QbYn QbYe Qd5 Qaa QbF Qwk Qaj QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEi(s pre en t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yx pre=Yx en -> (forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory en a) ->~YhEd s t ev.
Proof.
intros Nest X Hp Hi Ok Data Upper.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Packet:forall a,Yep s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y8s s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls&_&Cell).
destruct(YFq s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab&k&nod&ord&cap&size&stride&Tab&_& (A&B&C&D&E) &_&Above&_).
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Keep:forall a,Yep s ev a ->w2n rec<=w2n a ->w2n a<=w2n ev+136 ->scratchStart<=w2n a ->memory t a=memory s a).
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
End QbwR.
Module QbwS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QcC Qbdn Qbfv QbYn QC8 QbmA Qbm9 QbdV QbZ QbR QaG Qh3 Qaj Q3U Qa3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEj(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaB s ev rec ->YaB pre ev rec ->YBJ s pre ev rec ->YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->YxN t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_) ((Et&Ct&_) &_)Up(_&_&Cache)Eq D B r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YE in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
pose proof(f_equal snd Eq:globals pre=globals t)as G.
pose proof(f_equal fst Eq:memory pre=memory t)as Mem.
rewrite G in Et,Ct;rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaI s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Y8V s pre ev rec tail root stack Cs N Up)as U.
pose proof(YhJ pre t ev rec _(eq_sym Mem)U)as V.
pose proof(Ymq t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
pose proof(YpV pre t ws item(proj1(Cache ws item kb Prefix)) (eq_sym Eq)D B)as New.
refine(Ygun s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge _(Chain ev rec tail Cs)Read Clear Ptr Live Loc _ New Loss).
- intros q High;rewrite<-Mem;exact(proj1 Up q High).
- intros X Away _;exact Away.
Qed.
End QbwS.
Module QbwT.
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
Import QNb QZ QbZ QbF QB8 Qa3 QC1.
Open Scope N_scope.
Import ListNotations.
Lemma YhEk {F} (s t:state 64 F)ev rec tail base stack:nested_frames base stack((ev,rec)::tail) ->YaB s ev rec ->YiV s ev -> (forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->YfDb(memory t)ev rec tail=true.
Proof.
intros Nest((E&_&_&b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&_) & (b' &c' &ptr&B' &C' &_&Bound&Side) &_)Fits Keep.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold YiV,Ybk in Fits;rewrite H,C in Fits;cbn in Fits.
rewrite<-(Keep 8 ltac:(cbn;auto))in B.
rewrite<-(Keep 16 ltac:(cbn;auto))in H.
rewrite<-(Keep 232 ltac:(cbn;auto))in C.
unfold YfDb;apply Bool.andb_true_iff;split.
- exact(proj2(proj2(Ydyl t base stack ev rec tail b h c ptr Nest B H C Gap Side Size Lim Bound))(proj1 Fits)).
- apply N.leb_le;change(scratchStart<=w2n(theWord(Yj t ev 8)));rewrite B;exact Floor.
Qed.
End QbwT.
Module QbwU.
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
Import QLm QbYe Qat Qd5 Qaa Qao QaG QfJ QbF Qbd Qwk QN QbYc.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwM QbYn QbWc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhEl:YsJ pre t ev ->Y3m s t ev/\YE t ev.
Proof.
intros Tail.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YE t ev).
{ intros x Own High.
destruct(Y8s s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1 Ok rec x Fr Gap Cls Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhEm: (forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y3m s t ev.
Proof.
intros Upper q Own High.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
destruct(Y8s s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
rewrite Upper by(first[exact Low|intros i I;apply Away;cbn in I|-*;tauto]).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))).
Qed.
End Prefix.
End QbwU.
Module QbwV.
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
Import QC9 QLm QbYe Qat Qd5 Qaa Qao QaG QfJ QbF Qbd QN QbYc Qd3 Q6L QbwT QB8 QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwM QbYn QbWc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ QkI QbwK QOG.
Lemma YhEn(s t:S)ev rec tail l:YH ev ->w2n rec+104<=w2n ev ->xinv ev rec tail l s -> (forall a,YeN ev rec a ->Ye3 ev rec a -> (forall i,List.In i Ykb ->a<>(ev+n2w i)%w) ->cellP s ev rec a(memory s a) ->cellP t ev rec a(memory s a)) ->Y3m s t ev ->Y61 t ev rec.
Proof.
intros Fr Gap(Stack& (Full&_) &Pl&L)Watch Keep.
destruct Fr as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Full as(tab&keys&nodes&ord&cap&size&stride&Name&_& (Ord&Node&Keys&Low&_) & (log&data&count&lim&Log&_&_&Fit&_) &Bound&Before&_).
rewrite L in Log;injection Log as<-.
specialize(Before l L).
assert(H:w2n rec+104<=w2n l)by lia.
assert(Slot:Yj t ev 88=panSem.Word l).
{ unfold Yj;rewrite Keep;[exact L|left;exists tab;split;[exact Name|now left]|].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Window:forall a,w2n rec+104<=w2n a ->w2n a+8<=w2n l+24 ->cellP t ev rec a(memory s a)).
{ intros a A B.
assert(Dist:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I Eq;subst a;rewrite Yo in B by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply Watch.
- unfold YeN,YmL,YNz;repeat split;try lia;try(apply Dist;lia);intros i I;apply Dist;cbn[List.In]in I;intuition lia.
- split;[intros i I;apply Dist;cbn[List.In]in I;intuition lia|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Dist;unfold Ykb in I;cbn[List.In]in I;intuition lia.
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
Import QbwU Qa6.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Hypothesis Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo.
Lemma YhEo:YsJ pre t ev ->Y61 t ev rec.
Proof.
intros Tail.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
refine(YhEn s t ev rec tail l Fr Gap X _(proj1(YhEl s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp N0 X Hp Hi Ok Tail))).
intros a Clear Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec a Fr Gap Clear Away(proj1 Ok rec a Fr Gap Clear Hand Cell)))).
Qed.
Lemma YhEp:YaB pre ev rec ->YiV pre ev -> ~YE t ev -> (forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory t q=memory pre q) ->Y61 t ev rec.
Proof.
intros Live Fit Diff Upper.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
assert(Mid:Y3m s pre ev).
{ intros q Own High.
destruct(YFq s root stack ev rec tail l hp N0 X Hp Hi q Own High)as(_&Hand&_&Low&_).
destruct(Y8s s root stack ev rec tail l hp q N0 X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj2(proj2(proj2(proj1 Ok rec q Fr Gap Cls Hand Cell)))). }
destruct(YhEn s pre ev rec tail l Fr Gap X(fun a Cls Hand _ Cell=>proj2(proj1 Ok rec a Fr Gap Cls Hand Cell))Mid)as((v&P&V) &_).
assert(Same:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yj t ev i=Yj pre ev i).
{ intros i B A D E;unfold Yj;apply Upper.
- destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j J Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in J;intuition lia. }
split.
2:{ split;[contradiction|]. intros _ base st older Nest.
apply(QbwT.YhEk pre t ev rec older base st Nest Live Fit).
intros i I;apply Same;cbn[List.In]in I;intuition lia. }
exists v;split;[|rewrite Same by lia;exact V].
intros b c B C;rewrite Same in B,C by lia;exact(P b c B C).
Qed.
End Prefix.
End QbwV.
Module QbwW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbm QbYk QbYe QbDy QGa QQ7 QbWc QbYd QbWh QT Qao QaG QaN QQ QbO QjG Qbd Qac Qai QJ Qab Qaj QlC QY QN QG Qld QEO QbwH QbwV QbwK QB8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwU QbwM QbwQ QbYn QbYc QbZ QbF Qae Qd5 Qbef Qah Qaa Qas QfJ Qwk.
Lemma YhEq input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->lower<=clock t -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(Ydz(Yh f),h)=(rr,pre) ->YaZ rr ->YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall pre,evaluate(Ydz(Yh f),h)=(None,pre) ->YiV pre ev) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y61 t ev rec/\Y3m s t ev/\(~YE t ev ->~YIx t/\YhEL t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(Ydz(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaB en ev rec).
{ intros pre en rr Pre L Data.
apply(Yey pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qwk.Yep s ev(ev+n2w 88)%w)as Own.
destruct(YFq s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8s s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(Ydz(Yh f),h)=(rr,pre) ->YaZ rr ->YsJ pre t ev ->Y61 t ev rec/\Y3m s t ev/\(~YE t ev ->~YIx t/\YhEL t)).
{ intros pre rr Pre L Tail.
destruct(YhEl s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhEo s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya7 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgO[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as[(value& ->)|(exn& ->)].
- destruct(YfQX op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ refine(Reject pre None Prefix Logic.I _).
exact(YgQT h pre en mid post fin t f ev flag value Mh Prefix Data R(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
+refine(YhEp s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I) (Stack pre pre None Prefix Logic.I eq_refl) (RoomFit pre Prefix)_ _).
{ unfold YE;rewrite(f_equal globals Eq:globals t=globals mid);exact(proj1(proj2(YhEg input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhEh input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
+split.
*refine(YhEm s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Eq:memory t=memory mid),(f_equal fst Data:memory pre=memory en).
exact(YhEh input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E q Low Away).
*intros _;split;[|exact(YhEM mid t(f_equal(@Yx _)Eq) (proj1(YhEg input ctxt s0 k en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St Q E)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgLO input ctxt s0 k en mid ev rec[]D Reach A Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_introl Q)E(YgLK t mid(f_equal(@Yx _)Eq)Bad)).
intros a I;inversion I.
- destruct(YfQY op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre&en&mid&Prefix&Data&R&Q&E&F)].
+exact(Reject t _ Early eq_refl(Y0c t ev)).
+pose proof(proj1(Stack pre en None Prefix Logic.I Data))as(A&Cur&Empty&_).
exact(Reject pre None Prefix Logic.I(YgQZ h pre en mid t f ev exn Mh Prefix Data R A Empty(Ga en mid _ R E)E F)).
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
Import Qyx Q0e Qbk4 QFt QC8 Qat QaE Qae.
Open Scope N_scope.
Lemma YhEr {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->fresh_step x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After(hp&stop&Frame&Keys&Hi) (ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_&_&_&top&_&_&_& (Ht&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in H,Ht;rewrite H in Ht;injection Ht as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(Ygqd x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(Yxr x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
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
Import Q7r QGb QYz Qbms QC8 QbWV Qat QT QkW QbZ Qan Qah QaE QyO QQ Qa9 Qe8 Qac Qai Qaq QJ QaW QlC QY QN QG Qay Qak.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEs address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(YgXx input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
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
exact(YgwP address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(Yey x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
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
Import QnD QeR Qbf QgP Q9p QC9 Qblw QPE QGb Qbbu QQh QbYa QBu QZ QT Qqn Qd3 Qcq Qaa Qao QaH Qcd QaG QbI QfJ Qbm QsP Qqf QAF QQ QjG QfH Qfd Qac QFL Qaq QbD Qaj Qbv QlN QlC QB8 QN Qak Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylk o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeN ev rec a) (Hand:Ye3 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y7 x).
Lemma YhEt(x z:state 64 F)dst val r:Ywc[72;184]dst val=true ->YE x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->YiV x ev ->YiV z ev.
Proof.
intros Sq Ev Run Flow Fits.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
apply(Y1e x z ev Fits);intros j J;unfold Yj;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run))).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\YiV x ev).
Lemma entry_transfer:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlP x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YW3 o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpO;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I).
Qed.
Theorem YhEu(e:state 64 F)stmt bnd extra special suffix:Yjs special(effect_function bnd 5)suffix=true -> (forall f,bnd f=true ->Ytc f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydx Yic f=true \/extra f=true) ->YN site f args ->YcQ stmt e Inv site f args) -> (forall q,special q=true ->Ynx q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yea stmt e Inv q) ->Yea stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(Y1e x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBq _ e Inv T0 _(YpQ _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as((Ix&W) &Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcP f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgWk _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(Y1e x z ev Fits);intros i I;unfold Yj.
apply(YeQW x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgQG o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywg _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygu6 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgQG o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywg _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(Y1e x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros i I;rewrite<- (W i I);unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgXL ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgLf o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Ynx q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as((Ix&W0) &Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ exact(YhEt x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl Fits). }
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfwk x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YhEv(e y:state 64 F)stmt bnd extra special: (exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\ Yjs special(effect_function bnd 5)suffix=true) -> (forall f,bnd f=true ->Ytc f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,bnd f=true ->(Ydx Yic f=true \/extra f=true) ->YN site f args ->YcQ stmt e Inv site f args) -> (forall q,special q=true ->Ynx q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yea stmt e Inv q) ->Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj2(proj1(proj1(proj1 Seed)))))as St.
refine(Ygu7 e y key sh es tail ev rec Entry M Fr St entry_transfer _(YhEu e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgQG o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es M(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywg stmt e ev rec M Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgWk stmt e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
Theorem YhEw(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,Ydx Yic f=true ->YN site f args ->YcQ(Ydz(Yh f0))e Inv site f args) ->Entry e ->evaluate(Ydz(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YhEv e y _ Ytc(fun _=>false)Ynx _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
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
Import Qblw Q7r QqN QZ QT QkW Qfb QbZ QiP Qan Qaa Qao QbI Qah QzK QaU QyO QQ Qa9 Qe8 Qir Qac Qai Qaq QJ QlC QB8 QY QN QbH2 QG Qak Qas.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhEx(x z:S)ev:YH ev ->YiV x ev -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YiV z ev.
Proof.
intros(L&H&_)Fit K.
change(scratchStart<=w2n ev)in L;change scratchEnd with 2965299200 in H.
apply(Y1e x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhEy(start x z:S)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiV x ev ->YiV z ev.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros Fits;apply(Y1e x z ev Fits);intros i I;unfold Yj;apply Hz.
all:pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;try(intro Eq;apply(f_equal w2n)in Eq);rewrite ?Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhEz input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->YH ev ->YiV x ev ->YiV z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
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
intros(_&H&_)Fits;apply(Y1e x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YfcW input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbwa.
Module Qbwb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbYf QbYg QTq Qbn0 QC8 QqN Qat QT QiP Qao QbI QzK QaE QaU QfJ QsJ Qmf QQ Qir Qaq QJ QN QG Qak Qas.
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
Lemma YhF0(x t:S)ev rec addr site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec addr ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:Yw8 x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(YYP start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_&_&Data).
apply(Ygwf start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
pose proof LayoutX as(_&_&_&_&_&_&_& (_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_) &_).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.
Lemma YhF1(x z:S)ev rec a args p ls rt r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log builder msg fence first ev ->Yad x ev ->Y7 x ->cellP x ev rec a(memory x a) ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGe(set_locals ls(dec_clock x))ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:Yvl x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y6q x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_&Data&_) &_).
apply(Ygwf start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body). }
intros ws Low Top.
exact(Ygwg en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M(proj1(proj1(proj1 Cell)))Fr(YPH x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)Arg Body Low Top).
Qed.
End Writers.
End Qbwb.
Module Qbwc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 Qblw QbwX QbYh Qbbt QbWm Q7r QbcD QQx Q1q Qbd5 Q0e Qbda QbwY QGb QYz Qbmx QLm QbwZ Qbwa QbYf QbYg QTq QQh Qbwb QC8 QbWV QbYt Qat QZ QT QkW Q0t QDS QbZ Qan Qao Qcd QbI Qah QaE QfJ Qqf QdI Qmf QQ Qa9 QfH Qe8 Qac Qai Qaq QJ Qab Qaj QlC QB8 QY QN QG Qay QCE Qak QBB QbS6 Qas Qa6.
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
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhF2 start h pre f0 ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgbZ bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z) /\(YiV x ev ->YiV z ev)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\YiV pre ev.
Proof.
intros Kind Hit H Run Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec) /\YiV pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhEw s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->YiV z ev -> (((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec) /\YiV z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ YgO _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhEy start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply YmZ in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydz(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z') /\(YiV y ev ->YiV z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygbb s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YgC opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgR1 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhs opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgQU opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhEx x z ev Fr Fit High). }
3:{ exact(YhF1 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydz(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z/\YiV z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y31 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y/\YiV y ev)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|apply(Y1e u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(Y0a start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhEr start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhEx u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(conj(Pass(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Lemma YhF3 input ctxt s0 k sys lower h pre f0 ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\YiV pre ev.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygba s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(YhF2 start h pre f0 ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
intros St0 Handles Here Visit Enter Run Key.
destruct(YhEs address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap St0 Handles Here Visit Enter Run Key)as(R&L).
refine(conj R(conj L _)).
exact(YhEz input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap St0 Handles Here Visit Enter Run Key Fr).
Qed.
End Loss.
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
Import Qbdo Qbdn QbdZ QbwO QbdA Q4j Qnf Q7r QbYw QbdC QbwP QbnF Qbda Qbdb QbwQ Qbg3 QGb QYz Q8M Qbbk QbwR QTq QC8 QbWV Qbmj Qbm9 QbwS QbdV Qbdk QcM Qat QT Qan QaF FrameIterationWork QaG QfE Qah QyX QaE Qn2 QQ QbF Qac Qai QJ Qab QY QN QG Qay Qas.
Import QbwW QbwM QbWc QbO QbwH QbwK Qbwc Qbfw QdS.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhF4 input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YR(dec_clock x)Yz d ->Yl d=Yl x -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yl h=Yl d ->YE x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y61 t ev cont/\Y3m d t ev/\(~YE t ev ->~YIx t/\YhEL t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfN input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YE x ev)in Ev;unfold YE in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y61 t ev rec/\Y3m(Yl d)t ev/\(~YE t ev ->~YIx t/\YhEL t));rewrite Frame.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhEq input ctxt s0 k lower(dec_clock x)h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ Run Flow0).
2:{ intros pre Exec.
exact(proj2(Qbwc.YhF3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre(Yax op)ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj TxOrder(proj1(proj2 Old)))))). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YgaO input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgaL(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgR3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qbwd.
Module Qbwe.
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
Import QnS Qbrz Qbsl QoD QbWZ QeD QQx Qzw Qbtk QbuH QC8 QcM Qat QT Qan QaF FrameIterationWork Qa5 QbU QaG Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qb8 Qai QJ Qab QY QN QG Qay Qas.
Import Qbur Qbus Qbg1 QbWV QzQ Qbu5 QZZ Qbuq QfE Qnf QbI Qet Qbut QbwM QbWc Qbvs Qbvr QbbO QbR QbF QAk QbwN Qbwd QbwH QbwK Qbfw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhF5 lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y7 x ->Yli x ->Ysp x ->YVL(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybg(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yl en=Yl x ->List.In(w2n b)[240;241;242;245] ->YaI x ev rec tail ->Yad x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yl h=Yl en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y61 z ev rec/\Y3m en z ev/\(~YE z ev ->~YIx z/\YhEL z)) ->YhEV x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhEX start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(Ye8 x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhF4 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yn6 bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Quiet Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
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
Import QGb QYz Qbms QC8 QbWV Qat QT QkW QbZ Qan Qah QaE QyO QQ Qa9 Qe8 Qac Qai Qaq QJ QaW QY QN QG Qay Qak QbdD Q7r Qao Qzr Qbp.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhF6 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb4(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(YgaR input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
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
exact(YgwP address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(Yey x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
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
Import QX4 QC9 QGC Q7r QbcD QQx Qbfy QbgA QdU QGb QNU QTq QC8 Qat Qzr QT QU QkW Qan Qaa Qao Qbp QaG QfE Qah QaE Qgy QfJ Qmf QQ Qa9 QYh Qac Qai Qaq QJ Qab QY QN QG Qak Qas Qad QbgB QbmZ QgW Qbn9 Qyx Qfk QbmU QaW QFh QjC.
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
Theorem YhF7 input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YE h ev ->Yl h=Yl s ->Y7 s ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb4(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_& ((Rz&Cz) &_) &_) &_).
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof LiveX as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:Yr1 x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
destruct Names as[->| ->].
- destruct(Yghw bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYb op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Ygx2 ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qbwg.
Module Qbwh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 Qblw QbYb QGb QbwZ QbYx QNU QQh Qzr QZ QT Qd3 Qaa Qao Qcd Qbp QbI QV6 QDV QQ QjG Qac Q5f Qaq QbD QB8 QN Qak Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylk o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeN ev rec a) (Hand:Ye3 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y7 x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\YiV x ev).
Theorem YhF8(e y:state 64 F)f0: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcQ(before_mark Yb4(Yh f0))e Inv site f args) ->Entry e ->evaluate(before_mark Yb4(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YhEv o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgRN extra YgRM _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;unfold YgRN in B;apply andb_true_iff in B as[B Ne].
unfold YE9,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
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
all:(pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev;destruct En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->;destruct state_charge_writes_checked as(A&K&Fw);pose proof(YHw(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep).
2:{ apply(Y1e x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia. }
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgXL ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qbwh.
Module Qbwi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 Qblw QbwX Qwd Qbwf Qbbt Qbwg QbWm Q7r QbcD Qbwh QbdD QQx Q1q Qbd5 Q0e QbgB QdU QGb QYz Qbmx QLm Qble Qbwa QbYf QbYg QTq QQh Qbwb QC8 QbWV Qat Qzr QZ QT QkW Q0t QDS Qfb QbZ Qan Qaa Qao Qcd Qbp QaG QfE QbI Qah QaE QfJ Qqf QdI Qmf QyO QQ Qa9 QfH Qe8 Qac Qai Qaq QJ Qab Qaj QB8 QY QN QbH2 QG Qay QCE Qak QbS6 Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YhF9 input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb4(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->YH ev ->YiV x ev ->YiV z ev.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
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
intros(_&H&_)Fits;apply(Y1e x z ev Fits);intros i I;unfold Yj.
change scratchEnd with 2965299200 in H.
assert(Bound:w2n rec<=w2n(ev+n2w i)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YfcW input ctxt s0 k sys sys en z target v(ev+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhFA input ctxt s0 k sys lower h pre op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb4(Yh f0),h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcD bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\YiV pre ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgaQ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhF6 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:(((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec) /\YiV pre ev).
{ destruct Result as((((W&_&R) &Bg) &_) &Fit);exact(conj(conj(conj W R)Bg)Fit). }
refine(YhF8 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 Kind Mh _ _ Run).
- intros site f args Name Here Sender x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->YiV z ev -> (((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec) /\YiV z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhEy start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply YmZ in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb4(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z') /\(YiV y ev ->YiV z' ev)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
destruct(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key)as(R&L).
refine(conj R(conj L _)).
exact(YhF9 input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap St Ix Here' Path Enter' Body' Key Fr). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)| |].
2:{ apply(Y1e x z ev Fit);intros off Bound.
exact(proj2(proj2(YgtU off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender))). }
exact(YhF7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRB op h x site args Op Mh Visit Here _).
destruct(wmark(Yhs op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgRA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
4:{ exact(YhEx x z ev Fr Fit High). }
3:{ exact(YhF1 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb4(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z/\YiV z ev).
{ destruct Z as(L&R&Lay&Room);exact(Join L R Lay Room). }
refine(Y31 en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y/\YiV y ev)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su&Room);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|apply(Y1e u y ev Room);intros;unfold Yj;now rewrite(f_equal fst E:memory y=memory u)].
refine(Y0a start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su&Room);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhEr start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)|destruct Fresh as(_&_&_&_&Hi);exact(YhEx u y ev Fr Room Hi)]].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass&KeepFit).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(conj(Pass(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0))(KeepFit Fit)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass&KeepFit).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)(KeepFit Fit)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbwi.
Module Qbwj.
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
Import QMf QbdY Qbg6 Qbg9 Qbg8 Qbdm QZ QT Ql5 Qa2 QbZ Qcq Qc1 Qaa QbL Qao Qjt Qbj QaG QuB QQ QbO Qjq QgE Qx2 QpT Qac Qai Qbn QJ Qab Qaj Qjm Qk6 QY QN QG Qxp Qld Qae Qas QbwH QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFB input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YA8 s ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YhEL t/\~YE t ev/\forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:YjS ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YgbV s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygc8 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yzn entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Yghq s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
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
rewrite Gentry,(YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfR5 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuq opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Yghu input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(ChildActive&CurF&Watch&_).
split.
{ refine(YhEN entry final t child cr sp rec Gap B _ _ CurF Watch Final).
- apply Saved;unfold Ya;rewrite Slots by(cbn;auto);exact Mark.
- rewrite Marks by auto;unfold Yj;rewrite(f_equal memory AF:memory ready=memory opened);exact OldRec. }
split.
{ intro Same;unfold YE in Same,ChildActive;rewrite(f_equal snd Final:globals t=globals final),ChildActive in Same;injection Same as<-;lia. }
intros a H Ne;rewrite(f_equal fst Final:memory t=memory final).
rewrite(Watch a),(HighCell a ltac:(lia));[apply Older;right;split;[lia|exact Ne]|].
split;[right;lia|].
intro Eq;subst a;rewrite Yo in H by lia;lia.
Qed.
Lemma YhFC input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YA8 s ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
exact(proj2(proj2(YhFB input ctxt s0 k lower s t ev rec D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run))).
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
Import SourceSemantics Parameters.
Import QgW QKB QbWi Qbg6 QdU QE2 QZ QT Qch QcK QaG Qvg QbO Qbd Qai QdD QAl Qaf QJ QY QN QG Qld QbWh.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YhFD input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm s ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),u) ->lower<=clock u ->YA8 s ->~YgLM s.
Proof.
intros D start U P Site Run Time Rows(en&msg&Context0).
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:YE en child)by(unfold YE;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yj en child 112=Word msg)by(unfold Yj;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient& (Tables&Ix&Fld&Links) &Log&From&To&A&B).
pose proof(Ysn s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Ycf s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxq s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send&Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(Yggl input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient D U P Pro Whole Cut Ev Fr Ptr Live(eq_trans Jr Log) (eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv) (Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_&_&Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _(YJ _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yh guestFn_move_ether)by(rewrite(Qch.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(reached_trans _ _ _ _ _ _ Move Hit)as Read.
exact(YftS input ctxt s0 k en w y rv a lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Order Exit).
Qed.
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
Import SourceSemantics Parameters.
Import Qbm QbYk QbYe QQ7 QbWc QbWh QT Qao QaG QaN QQ QbO Qbd Qac Qai QJ Qab Qaj QY QN QG Qld QbwH QbwV QbwK QB8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwU QbwM QbwQ QbYn QbYc QbZ QbF Qae Qd5 Qbef Qah Qaa Qas QfJ Qwk.
Import QbeW Q5O Qbwj Qbwk Qbk2 Qbg6 Qzr Qbp QaN QbeU.
Lemma YhFE input ctxt s0 k lower(s h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->lower<=clock t -> (f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(before_mark Yb4(Yh f),h)=(rr,pre) ->YaZ rr ->YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall target u en,caller_path Yb4 target u(Yh f)h ->reached(Yh f)h Ybm en ->Yx en=Yx u ->YFr u en ->YA8 en) -> (forall pre,evaluate(before_mark Yb4(Yh f),h)=(None,pre) ->YiV pre ev) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y61 t ev rec/\Y3m s t ev/\(~YE t ev ->~YIx t/\YhEL t).
Proof.
intros D start U P Hit Time Kind Nest X Hp Hi Ready Rows RoomFit HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb4(Yh f),h)=(rr,pre) ->YaZ rr ->Yx pre=Yx en ->YaB en ev rec).
{ intros pre en rr Pre L Data.
apply(Yey pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qwk.Yep s ev(ev+n2w 88)%w)as Own.
destruct(YFq s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(Y8s s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb4(Yh f),h)=(rr,pre) ->YaZ rr ->YsJ pre t ev ->Y61 t ev rec/\Y3m s t ev/\(~YE t ev ->~YIx t/\YhEL t)).
{ intros pre rr Pre L Tail.
destruct(YhEl s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
split;[exact(YhEo s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)|].
split;[exact K|intro No;contradiction]. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybm en ->evaluate(Ybm,en)=(rr,mid) ->Y7 en).
{ intros en mid rr R Eval.
pose proof(Ya7 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Ygdr h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(Y0c t ev)). }
destruct(classic(YsJ pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybm en ->Y7 en).
{ intros en Here;destruct(evaluate(Ybm,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(Yge6 f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
split.
- refine(YhEp s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I) (Stack pre pre None Run Logic.I eq_refl) (RoomFit pre Run)_ _).
{ unfold YE;rewrite(f_equal globals Back:globals t=globals mid);exact(proj1(proj2(YhFB input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call))). }
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhFC input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
- split.
+refine(YhEm s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Run Logic.I)_).
intros q Low Away;rewrite(f_equal(@memory 64 _)Back:memory t=memory mid),(f_equal fst Mem:memory pre=memory en).
exact(YhFC input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call q Low Away).
+intros _;split;[|exact(YhEM mid t(f_equal(@Yx _)Back) (proj1(YhFB input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St Live U P Le Call)))];intro Bad.
pose proof Arena as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
refine(YgLN input ctxt s0 k en mid ev rec[]D Root Act Arena(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp(conj Fit Bound))))) (conj Fr(conj Gap _)) (or_intror(YhFD input ctxt s0 k lower en mid D U P Root Call Le Live))Call(YgLK t mid(f_equal(@Yx _)Back)Bad)).
intros a I;inversion I.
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
Import Qbdx Qnf Qbdv Q7r QbcD QQx Qbdu Qbfw QbgC Qbg3 QbgA Q8M QC8 QbWV Qbmj Qbm9 QbwS Qbdk QcM Qat QT Qan QaF FrameIterationWork QaG QfE Qah QyX QaE Qn2 Qmf QQ QbF Qac Qai QJ Qab QY QN QG Qay QdS Qas.
Import QbwH QbwK Qbwi.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwl QbwM QbWc QbuG QbO.
Lemma YhFF input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) ->forall d op h t ret ev cont,reached YR(dec_clock x)Yz d ->Yl d=Yl x -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yl h=Yl d ->YE x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cont) ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->Y61 t ev cont/\Y3m d t ev/\(~YE t ev ->~YIx t/\YhEL t).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active cont LocalSite Frame Op LocalHit HH Act CT Run Flow0.
assert(H:Yl h=Yl(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfN input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qmf.Ykx(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkL bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YE x ev)in Ev;unfold YE in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
cbn[dec_clock set_clock globals]in Cur;rewrite Cur in CT;injection CT as<-.
change(Y61 t ev rec/\Y3m(Yl d)t ev/\(~YE t ev ->~YIx t/\YhEL t));rewrite Frame.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
refine(YhFE input ctxt s0 k lower(dec_clock x)h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)Lt Kind Nest Xs Hp Hi _ _ _ Run Flow0).
3:{ intros pre Exec. exact(proj2(Qbwi.YhFA(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)). }
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yghx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgcU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgcS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgXw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhAb(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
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
Import Parameters.
Import SourceSemantics.
Import QnS Qbrz Qbsl QoD QbWZ QeD QQx Qzw Qbtk QbuH Qbfw QC8 QcM Qat QT Qan QaF FrameIterationWork Qa5 QbU QaG Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qb8 Qai QJ Qab QY QN QG Qay Qas.
Import Qbur Qbus Qbg1 QbWV QzQ Qbu5 QZZ Qbuq QfE Qnf QbI Qet Qbut QbwM QbWc Qbvs Qbvr QbbO QbR QbF QAk Qbwe Qbwm QbwH QbwK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhFG lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y7 x ->Yli x ->Ysp x ->YVL(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybg(YaX(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yl en=Yl x ->List.In(w2n b)[240;245] ->YaI x ev rec tail ->Yad x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yl h=Yl en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->Y61 z ev rec/\Y3m en z ev/\(~YE z ev ->~YIx z/\YhEL z)) ->YhEV x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch Rule.
refine(YhF5 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Other].
2:{ refine(Rule en b h z r ev rec tail Pc Site Frame _ C Buffer Hit H Body Flow).
cbn[List.In]in Kind|-*;intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(Ye8 x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
exact(YhFF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yn6 bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev rec Site Frame Value Hit H(proj1 C) (proj1(proj2 C))Body Flow).
Qed.
End Cleanup.
End Qbwn.
Module Qbwo.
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
Import QnD QZZ QgW Qblu QbfF Qbly Qblv Qblx Qbkk QKf QbfY Qblz QA3 QdU QGb QC8 QbWV Qat QZ Qhg QT QU QbZ Qan QaF Qaa QbL Qao Qbj QFv QaE QQ Qa9 Qac Qai QAI QJ Qab QY QnA QN QkG Qdm QG Qay Qba QB8 QBJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFH input ctxt initial k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp m v,reached Yz d Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ Yl t=Yl last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ YaB s ev rec/\YaB a ev rec/\ ((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre ev) ->YiV a ev) /\ record_words s a rec/\YpO s a ev/\ Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\ Ygrq s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YguA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&At&Next&Flow&Run&Cm&Kind&Ca&Mark&_&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&FitA&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(YggD a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YggX en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(Ygfo en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Site Path U P Time Floor(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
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
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
split;[exact Orig|split;[exact Stack|split;[exact FitA|]]].
refine((conj Saved(conj Above(conj(conj Watch Step)_)))).
exact(YguB input ctxt initial k sys d s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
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
Import Qblu QbwO QbYc QbYe Qd5 Qaa QbF Qwk QN Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFI(s a t:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb -> (forall q,w2n rec<=w2n q ->memory t q=memory a q) ->~YhEY s t ev.
Proof.
intros Nest X Hp Hi(Watch&_)Upper.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:forall q,Yep s ev q ->scratchStart<=w2n q ->memory t q=memory s q).
{ intros q Own Floor.
destruct(Y8s s root stack ev rec tail l hp q Nest X Hp Hi Own Floor)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp Nest X Hp Hi q Own Floor)as(_&Hand&_&Low&_).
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
End Qbwp.
Module Qbwq.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD Qblu Qbwp QbwO Qfk QbWZ QbwP QbnU Qbfv QGb Qbbl QbmU QC8 Qbm9 Qhv QbZ Qc1 Qaa QbR QaG QbF Q3U Qa3 QiA Qru Qb0 QcC Qbkk.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFJ(start s a z t:S)ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaB s ev rec ->record_words s a rec ->YpO s a ev ->Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb -> (forall q,w2n rec<=w2n q ->memory t q=memory a q) ->YE t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yjd t cr ev rec(n2w 2)m ->Ygrq s z bs pl rows n bo arr tx log buf address msg fence first lo kb -> (forall ws item,Yaz s ws item ->Ya5 start ws ->w2n pl+64<=w2n ws ->w2n ws+40<=w2n bs ->Yr1 z t ws bs) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YxN t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Keep Above Packet Upper Et Ct Link LayoutZ Band World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&Work&PL&Placed&Loc&Prefix&Sep&Rows).
unfold YE in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaI s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N)))as Trans.
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
assert(AboveAll:YpO s t ev).
{ intros q I;rewrite Upper by lia;exact(Above q I). }
assert(V:spill_chain t child cr((child,cr)::(ev,rec)::tail)).
{ refine(spill_child _ _ _ ev rec(n2w 2)m _ ltac:(discriminate)Link _).
apply Trans;intros q([(i&Small& ->)|Hi] &Away).
- rewrite Upper by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
exact(Keep i ltac:(lia)).
- exact(AboveAll q Hi). }
pose proof(Ymq t child cr _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((l&X) &_).
pose proof X as(_& (_&Tf&_) &_).
pose proof(proj1 Prefix)as(hp&Hp&_&Limit&_).
assert(Stable:~YhEY s t ev).
{ exact(YhFI s a t ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo kb N X Hp Limit Packet Upper). }
destruct(YhEb start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|Damage].
- destruct(LayoutZ ws item labels Placed Sep Rows Prefix)as(_&End).
refine(Ygxa s z t ws item pl bs(proj1 Prefix) (proj1 End) (Band ws item(proj1 Prefix)Work PL _)Change).
destruct Change as(w&q&Other&_&Small&Fit&_).
destruct(live_cache_unique s ws item w q(proj1 Prefix)Other)as(-> & ->);lia.
- destruct Edge as[Eq|Older].
+injection Eq as<- <-;destruct Damage as[Bad|(No&_)];[exact(Stable Bad)|exact(No A)].
+destruct Damage as[Diff|(_&No)].
*destruct(YgWF root stack ev rec tail r p N Older)as(prev&I&_).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhEe s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
*apply(No r);exists ev,rec,tail;auto.
Qed.
End Qbwq.
Module Qbwr.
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
Import QDI QZZ Qbnf QxL QJO Qblv Qbfh QJP Qbwo Qbwq Qbfg QA3 QbgR Qbg9 Qbg8 Qbfv QdU Qb3 QC8 Qbm9 QeB Qat QT Qan QaF Qaa QbL Qbj QaG QaE QQ Qa9 Qai QJ QaW Qab Qaj QY QN QG Qay Qae Qba Qas QbwM QbYc QbYe Qd5 QbF QbwH QbwV QbwK QZ QB8 QBJ QbwT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFK input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s -> (forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre parent) ->Y61 t parent cont/\Y3m s t parent/\YhEL t.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X Fit.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhFH input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Yghu input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YE in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(hp0&Hp0&_&Hi&_).
assert(FieldsSame:forall i,i<=232 ->Yj t ev i=Yj a ev i).
{ intros i Small;destruct Fr as(_&R&_);change scratchEnd with 2965299200 in R.
unfold Yj;rewrite AboveChild,High;[reflexivity| |];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split.
2:{ split.
- intro Same;unfold YE in Same,Active;rewrite(f_equal snd Exit:globals t=globals final),Active in Same;injection Same as<-;lia.
- intros _ base frames older Chain.
apply(QbwT.YhEk a t ev rec older base frames Chain ActiveA(RoomA Fit)).
intros i I;apply FieldsSame;cbn[List.In]in I;intuition lia. }
assert(Mid:Y3m s a ev).
{ intros q Own FloorQ.
destruct(Y8s s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))). }
destruct(YhEn s a ev rec tail l Fr Sep X(fun q Cls Hand Away Cell=>proj2(proj1 Commit q Cls Away Hand Cell))Mid)as((v0&Place&Slot) &_).
exists v0;split;[|rewrite FieldsSame by lia;exact Slot].
intros b c B C0;rewrite FieldsSame in B,C0 by lia;exact(Place b c B C0). }
split.
2:{ exact(YhEN entry final t child cr sp rec Gap Cap SavedMark(proj1(proj2 Record))Continuation Watch Exit). }
intros q Own FloorQ.
destruct(Y8s s root stack ev rec tail l hp0 q Nest X Hp0 Hi Own FloorQ)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp0 Nest X Hp0 Hi q Own FloorQ)as(_&Hand&_&Low&_).
rewrite AboveChild by lia;rewrite High by lia.
exact(proj2(proj2(proj2(proj1 Commit q Cls Away Hand Cell)))).
Qed.
End Qbwr.
Module Qbws.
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
Import QLm QbYe Qat Qd5 Qaa Qao QaG QfJ QbF Qbd Qwk QN QbYc Qblc QbwH QbwV QbwK.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwM QbWc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Definition YhFL(s0 t0:S) (parent cr:word 64) :=Y61 t0 parent cr/\Y3m s0 t0 parent/\(~YE t0 parent ->~YIx t0/\YhEL t0).
Lemma YhFM: ~YhFL s t ev rec ->YgtN s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YE in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YE t ev).
{ intros x Own High.
destruct(Y8s s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhEn s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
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
End Qbws.
Module Qbwt.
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
Import QC9 Qao QaG QfJ Qbd Qwk QbYc Qd3 Q6L Qblc QY8 Qblh QblZ Qbll QAB Q7r QLm QbYe Qat Qd5 Qaa QbF QJ Qab QN Qbws QbwV QbwK QZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qae QbwM QbWc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhFN(z:S): (forall q,YeN ev rec q ->(forall i,List.In i Ykb ->q<>(ev+n2w i)%w) ->Ye3 ev rec q ->cellP s ev rec q(memory s q) ->Ylk s z bs tx msg fence first ev rec q) ->YsJ z t ev ->YhFL s t ev rec.
Proof.
intros Watch Tail.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YE t ev).
{ intros x Own High.
destruct(Y8s s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFq s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
split.
{ refine(YhEn s t ev rec tail l Fr Gap X _(fun x Own High=>proj1(Keep x Own High))).
intros x Cls Hand Away Cell.
exact(proj2(proj1(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell)))). }
split;[intros x Own High;exact(proj1(Keep x Own High))|].
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
intros No;exfalso;apply No;refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFO post last ca o:Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true -> (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YsJ after t ev) ->YhFL s t ev rec.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhFN post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaM _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
End Qbwt.
Module Qbwu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc7 QBJ QZZ QbgH Qbg1 Qbfw QRU QbFC QkL Qd5 QaF FrameIterationWork QbL QaG Q4F QaN QQ QbF Qac QJ Qab QN.
Import Qbws QbwU QbYk Qae QbwV QbwK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhFP(s d h t:S)second r hp root stack parent cont tail l:YghU bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yl d=Yl s ->reached Yz d(creation_body second)h ->Yl h=Yl s ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yn s hp ->w2n hp<=scratchStart ->~YhFL s t parent cont ->YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl pre ->YghT bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YE in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhEl s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y0c pre parent))as(K&A).
apply Lost;change(YhFL s(Yl t)parent cont);rewrite Back.
split;[exact(YhEo s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y0c pre parent))|].
split;[exact K|intro N;exact(False_rect _(N A))]. }
destruct(YRe h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target Yjy[] (creation_body second)=Some(YDi second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(YAr _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YE in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End Qbwu.
Module Qbwv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZZ QgW Qblj Qblk Qblc QbfD QbgQ QbgH QbgR Qbfw QC8 Qat Qd5 QaF QaE QQ QbF Qac QJ Qab QN Qblm QY8 Qa9 QG QaG QY Qblp Qay QT Qbm0 Qblv Qai Qan.
Import Qbwr Qbwt Qbws Qbwu QblY Qbli Qbg1 QbU FrameIterationWork Qbm QbYk QaW.
Import QbwH QbwV QbwK QB8 QBJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhFQ(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let d:=Ybg(YaX s)pc in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeW bs tx msg fence first s ->YghU bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->reached Yz d(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre parent) ->YhFL s t parent cont.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Flow Fit.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
apply NNPP;intro Lost.
pose proof(YhFM s t parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhFP bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(Ygtk s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Yn6 bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Ygu4 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
- exfalso.
destruct Hit as(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&EqPre&Origin&Entry&At&Outcome&Setup&Body&InnerFlow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&OldWatch&Warm&prior&ca&Cut&PriorLive&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive&Nonce&Reject).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YE in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YE in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
apply Lost.
exact(YhFO s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap Nest X Heap Hi _ last ca o Nonce Reject).
- apply Lost.
destruct Flow as[(v&Ret)|(ex&Err)].
+destruct(YhFK input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ v Ret)root stack parent cont tail l Nest X Fit)as(Place&Frozen&Mark).
split;[exact Place|].
split;[exact Frozen|intros _;split;[|exact Mark];intro Shape].
destruct(YgtE s bs pl rows n bo arr tx log buf address msg fence first lo t input ctxt s0 k d kb h t second r lower D Site Via U P Time Floor eq_refl Layout Order Before After Mh Miss Shape(or_introl(ex_intro _ v(conj Ret eq_refl))))as(en&ca&z&last&o&m&G).
repeat match type of G with _/\ _=>destruct G as(_&G)end.
destruct G as(ex&Err&_);congruence.
+destruct(YguD input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))as(ev&rec&Stack&_&_&_&Watch&Step).
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YE in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
exact(YhFN s t ev bs tx msg fence first root stack rec tail l heap Nest X Heap Hi t Watch(Y0c t ev)).
Qed.
End Loss.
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
Import Qbf QC9 Qbcr Qblw Qbcs QGb QbwZ Qbbu QQh QbYa QBu QbFA Qd3 Qao QbI QAF QQ Qfd Qac Qaq QJ QbD QB8 QY QN Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylk o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeN ev rec a) (Hand:Ye3 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y7 x).
Local Abbreviation Entry:=(fun x=>Live x/\record_words o x rec).
Local Abbreviation Inv:=(fun x=>Entry x/\YiV x ev).
Definition YhFR:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma YhFS early second:exists k sh args suffix,creation_cut early second=Seq YhFR(DecCall k sh(strlit "stack_pop")args suffix) /\ Yjs(pair_store second 2)(effect_function(YgZV second)5)suffix=true.
Proof. destruct early,second;do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. Qed.
Lemma YhFT(h y:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcQ(creation_cut early second)h Inv site f args) ->Y5X(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yjs(pair_store second n)(effect_function(YgZV second)5)q=true ->Yea(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YhEu o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move h(creation_cut early second) (YgZV second) (fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold YgZV in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfXa in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold YgZV in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfXa in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YgZX _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YgZX _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhFS early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhFR,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YdA _(Yb2 8)YhFR ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(entry_transfer o bs tx msg fence first ev rec a P Move)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj2(proj1(proj1(proj1 Ie)))))as St.
refine(Ygu7 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At(Ix&W)Enter Body Fl.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
split;[split|].
- exact(YgQG o bs tx msg fence first ev rec a Fr Gap Clear P Move stmt e stmt(strlit "stack_pop")es Me(or_intror eq_refl)Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywg stmt e ev rec Me Fr stmt(strlit "stack_pop")es ltac:(auto)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
- intros i I;exact(proj2(YgWk stmt e ev rec(rec+n2w i)%w _ Me Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))stmt(strlit "stack_pop")es eq_refl Here x p ls rt r z At(conj Sx(W i I))Enter Body Fl)).
Qed.
End Prefix.
End Qbww.
Module Qbwx.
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
Import QC9 Qbl2 QbdF QTd Qyx QbWm Q7r QQx Qbcw Qbcs QGb QTq QC8 Qat QvH Qan Qao QbI QaE QQ QN Qas Qad.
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
Lemma YhFU x z hp top:fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws&item&labels&Work&PW&Placed&Loc&Cache&Gap0&Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb Out Floor(proj1 Work)Before After Rows Cache)as(NewRows&NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&q&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
pose proof(Yde x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.
Theorem YhFV h early second:mapped h ->YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y5X(creation_cut early second)h(fun x=> ((Ylk s x bs tx msg fence first ev rec watch/\ Has x/\YvM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkL bs pl rows n bo arr tx log buf msg fence first x/\Ymi s x ev msg) /\ Yad x ev/\Y7 x) /\record_words s x rec).
Proof.
intros M Steps;apply(YgZk _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgZZ early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yde x hp q H Q)as ->;exact Bound. }
destruct(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
exact(conj(conj(conj Wz(conj(YhFU _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
End Qbwx.
Module Qbwy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QBJ Qbwx QbdF QTd QGC QbWm Q7r QbcD QQx Qbcw Qbcs Qbfz Qbfy QdU QGb QbcZ Qble Qbwa QbYf QTq QC8 Qat QZ QT QU QkW QvH Qan Qaa Qao QbI Qah QaE Qgy Q4F QQ Qa9 QYh Qac Qai Qaq QJ Qab QB8 QY QN QG Qak Qas Qad.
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
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhFW input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yj z ev off=Yj x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YghI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(YgYr input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yec en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgRS input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgtR off Small input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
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
Theorem YhFX h early second:mapped h ->YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y5X(creation_cut early second)h(fun x=> (((Ylk s x bs tx msg fence first ev rec watch/\ Has x/\YvM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkL bs pl rows n bo arr tx log buf msg fence first x/\Ymi s x ev msg) /\ Yad x ev/\Y7 x) /\record_words s x rec) /\YiV x ev).
Proof.
intros M Steps;apply(YgZk _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit((((W&Lx&Rest) &Bg) &Rx) &Fit)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgZZ early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yde x hp q H Q)as ->;exact Bound. }
destruct(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
split;[|exact(YhEx x z ev Fr Fit(fresh_high _ _ _ _ Out))].
exact(conj(conj(conj Wz(conj(YhFU bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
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
Import Ast HostMemory.
Import QbdG QC9 QbdM QbnW QbdL QBJ Qbww Qbwy QbeO Qblw QbdF Qfk Qyx QbWm Q7r QQx Qbcs Qbfz QdU QGb QYz Qbmx QLm Qbwa QbYf QbYg QTq QQh Qbwb QC8 QbWV QFh Qat QZ QT Qag QkW Qaw Qd3 QbZ Qan QaF Qao QbI Qah QaE QfJ QbEz Qcm Q4F Qqf QdI Qmf QQ Qa9 QfH Qac Qai Qaq QJ Qab Qaj QB8 QY QlJ QN QG Qas.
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
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhFY input ctxt s0 k sys d lower h pre early second ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(Qbcs.creation_cut early second,h)=(None,pre) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeN ev rec watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->YiV pre ev.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygaa s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygaz Ygb1).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaj _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaj _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhFX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y0a start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
refine(proj2(YhFT s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre early second Mh _ Pair _ Run)).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YjF start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit((((WaX&Lx0&Other) &BgX) &Rx) &Fit)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->YiV z ev -> (((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec) /\YiV z ev).
{ intros((W&T) &Bg)R LayoutZ FitZ;exact(conj(conj(conj(conj W(conj LayoutZ T))Bg)R)FitZ). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgZ YNb _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygdh s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YghJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)| |].
2:{ apply(Y1e x z ev Fit);intros off Bound.
exact(proj2(proj2(YhFW off ltac:(lia)s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body))). }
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
{ destruct(YgZ Yjy _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
4:{ exact(YhEy start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Fit). }
3:{ exact(YhF0 start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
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
Import QnS Qbrz Qbrp Qbsl QoD QbWZ QeD QQx Qzw Qbtk QbuH Qbfw QC8 QcM Qat QT Qan FrameIterationWork Qa5 QaG Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qb8 Qac Qai QJ Qab QY QN QG Qay Qas.
Import Qbur Qbus Qbg1 QbWV QzQ Qbu5 QZZ Qbuq QfE Qnf Qet Qbut QbwM QbWc Qbvs Qbvr QbbO QbF QAk Qd5 Qbwe Qbwm Qbwn Qbwv Qa3 Qbwz QBJ Qbbt Qbcs QLm QC9 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhFZ lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->Qbr.driver_prefix head x ->Yan Yaq x=true ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeW bs tx msg fence first x ->YfW x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y7 x ->Yli x ->Ysp x ->YVL(dec_clock x)y ->YhEV x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch.
refine(YhFG start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Old Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(Ye8 x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank.
destruct Pc as(pc& ->).
assert(Cre:exists second,Yax(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Kind as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Yn6 bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YjF _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(YghV bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YE in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(Ymq x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(Ygw x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
refine(YhFQ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow _).
intros pre Exec.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YkJ(dec_clock x)ev rec 112 Fr Gap(proj1 Xt)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(change(YE x child)in E';unfold YE in E';rewrite E in E';now injection E').
subst child.
exact(YhFY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys _ lower h pre false second ev rec kb(ev+n2w 112)%w D Sys(reached_trans _ _ _ _ _ _ Iter Site)Hit U P Time ltac:(lia)Order H Exec Before After Buffer Arena Fr Gap(proj1 Xt)Cls Hand Cell TickLayout(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj(proj2(proj1(proj2 Gx))) (proj1(proj2 TickRead)))) (proj1 TickRead ev E)).
Qed.
End Cleanup.
End Qbx0.
Module Qbx1.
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
Import QN Qao Qb1 Qn2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaL Qb8v QZ QDO Qno Qbv Qae Qau Qjv Qbrb Qt4 Qb1 Qaa QbZ QaG QdI.
Lemma head_reads {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yuv bs pl rows n bo arr tx log builder msg fence first s ->YLl s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L)).
destruct(YVR s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma YhFa {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:Yuv bs pl rows n bo arr tx log builder msg fence first s ->YE s ev ->exists a b,Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(_&child&rec&a&b&_&_&_& (E&_) &L)Act.
unfold YE in*;rewrite Act in E;injection E as<-;now exists a,b.
Qed.
Lemma guard_reads {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec:Yuv bs pl rows n bo arr tx log builder msg fence first s ->YE s ev ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YaB t ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall q,w2n rec<=w2n q ->memory t q=memory s q) ->YbD t msg ->YrN s t bs tx msg ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros R E Tables St Fr Low Gap High Order Re.
destruct(Re(head_reads s bs pl rows n bo arr tx log builder msg fence first R))as(Reads&Keep).
refine(Yh4r t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Low Gap(proj1 St)_).
destruct(YhFa s bs pl rows n bo arr tx log builder msg fence first ev R E)as(a&b&_&_&A&B).
assert(H:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;apply High;destruct Fr as(L&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybi;unfold Y8 in*;unfold Yj in H,Keep;split;rewrite H,Keep by auto;assumption.
Qed.
End Qbx1.
Module Qbx2.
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
Import Qbx1 Qjv Qat QZ Qao QaG QpP QdI QkD QlE Qe8 Qcp Qab QN Qds Qbs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(Yuv(F:=F)bs pl rows n bo arr tx log builder msg fence first).
  Definition YhFb(s:S)ev:Prop:=YeT s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma YhFc(s:S)ev:RH s ->YE s ev ->YhFb s ev.
Proof.
intros R A;exact(conj(proj1 R)(YhFa s bs pl rows n bo arr tx log builder msg fence first ev R A)).
Qed.
Lemma YhFd(s:S)ev rec:YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->YhFb s ev ->RH s.
Proof.
intros Fr L Gap St(Ix&a&b&Link).
split;[exact Ix|exists ev,rec,a,b;exact(conj Fr(conj L(conj Gap(conj St Link))))].
Qed.
Lemma YhFe(s t:S)ev:YhFb s ev -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall q,w2n q+8<=scratchStart ->memory t q=memory s q) -> (forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->YhFb t ev.
Proof.
intros(Ix&a&b&L)K D B W H.
split;[exact(YUa s t _ _ _ _ _ _ _ _ _ _ _ _ Ix K D B W)|].
exists a,b;exact(YzE s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L K D B W H).
Qed.
Lemma YhFf(s t:S)ev:Yl t=Yl s ->YhFb s ev ->YhFb t ev.
Proof.
intros E R;refine(YhFe s t ev R _(f_equal memaddrs E)(f_equal be E)_ _).
- intros;now rewrite(f_equal globals E:globals t=globals s).
- intros;now rewrite(f_equal memory E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal memory E:memory t=memory s).
Qed.
Lemma YhFg(s t:S)ev hp top:YhFb s ev ->table_heap_frame s t hp top -> (forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->YhFb t ev.
Proof.
intros(Ix&a&b&Tables& (floor&Rows) &Links) [H P Al Span BG TG D B W]Slots.
pose proof(YfYg s t bs pl rows n bo arr tx log builder msg fence first hp top Ix H P Al Span BG TG D B(fun q _=>W q))as New.
destruct(YfYh s t bs pl rows n bo arr tx log builder msg fence first ev floor a b hp Tables H Rows Links D B(fun q _=>W q)Slots)as(R&L).
split;[exact New|exists a,b;exact(conj(proj1(proj1 New))(conj(ex_intro _ hp R)L))].
Qed.
End ReturnReads.
End Qbx2.
Module Qbx3.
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
Import Qjv Qbx2 QbW QZ QgB Qag QfX Qhj Qaa QbL QaG QQ Qb9 QrL QN Qf0 Qaz Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhFh(s t:S)p bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ycp t ->evaluate(YxA,s)=(None,t) ->YE s p ->YhFb bs pl rows n bo arr tx log builder msg fence first s p ->Yuv bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Ms Stack Run P RR.
pose proof Stack as St.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct St as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
change(YE s ev)in A;unfold YE in A,P;rewrite P in A;injection A as<-.
destruct Stack as(v&b0&_&_&_&Av&Cr&More).
unfold YE in Av;rewrite Ev in Av;injection Av as<-.
rewrite Cur in Cr;injection Cr as<-.
destruct(YoS en u p rec err rv[]eq_refl Ms E P C Fr Gap eq_refl Body)as(_&High).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
refine(YhFd _ _ _ _ _ _ _ _ _ _ _ _ _ p rec Fr Lo Gap(conj Ev(conj Cur More))_).
refine(YhFe _ _ _ _ _ _ _ _ _ _ _ _ s(set_locals(locals s)u)p RR _ D Byte(fun a B=>Words a ltac:(lia))_).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];cbn;tauto.
- intros j J;unfold Yj;apply High;split.
+intros i I Eq;apply Ydy in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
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
Import QbsE QbY3 QoD Qzw Qjv Qt4 Qbx3 Qbx2 QXe QcM Qat QgB Qfb Qcw Qge Ql3 Qcn FrameIterationWork Qa5 QaG QaE QaR QQ QbF Qb9 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhFi(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbX start x ->YbX start y ->Yh68 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->G en ->YkO x en ->Ysr x en child rec p r kind m tail ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhFb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z p) ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Yps x mid en(Ynk x mid Eq) (Yps mid ep en Prot(Ynk ep en Same)))as Protection.
destruct(Y0n start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(St:Ycp y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Rz.
destruct Suffix as[EndZ|(h&u&H&Catch&U)].
- destruct St as(v&b&Fr&Lo&Gap&Stack).
pose proof(proj1 Stack)as Act;unfold YE in Act.
rewrite(f_equal globals EndZ:globals y=globals z),(proj1 Exit)in Act;injection Act as<-.
exact(YhFd _ _ _ _ _ _ _ _ _ _ _ _ y p b Fr Lo Gap Stack(YhFf _ _ _ _ _ _ _ _ _ _ _ _ z y p EndZ Rz)).
- assert(Su:Ycp u)by(change(Ycp(Yl u));now rewrite<-U).
refine(Y39 _ _ _ _ _ _ _ _ _ _ _ _ u y U _).
refine(YhFh h u p _ _ _ _ _ _ _ _ _ _ _ _ _ Su Catch _(YhFf _ _ _ _ _ _ _ _ _ _ _ _ z h p H Rz)).
+change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Call Me).
+unfold YE;rewrite(f_equal globals H:globals h=globals z);exact(proj1 Exit). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbx4.
Module Qbx5.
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
Import Qjv Qbx2 Qat QZ Qab QN Qds Qbs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnReads.
Context {F:Type} (bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Local Abbreviation RH:=(Yuv(F:=F)bs pl rows n bo arr tx log builder msg fence first).
Definition YhFj(i:N):=(i=168 \/i=176) \/ (i=24 \/i=40).
Definition YhFk(base s:S)ev:Prop:=YhFb bs pl rows n bo arr tx log builder msg fence first s ev/\ forall i,i=24 \/i=40 ->Yj s ev i=Yj base ev i.
Lemma YhFl base(s t:S)ev:Yl t=Yl s ->YhFk base s ev ->YhFk base t ev.
Proof.
intros E(R&Buf);split;[exact(YhFf _ _ _ _ _ _ _ _ _ _ _ _ s t ev E R)|].
intros i I;exact(eq_trans(f_equal(fun x:S=>Yj x ev i)E)(Buf i I)).
Qed.
Lemma YhFm base(s t:S)ev:YhFk base s ev -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall q,w2n q+8<=scratchStart ->memory t q=memory s q) -> (forall i,YhFj i ->Yj t ev i=Yj s ev i) ->YhFk base t ev.
Proof.
intros(R&Buf)K D B W H;split.
- exact(YhFe _ _ _ _ _ _ _ _ _ _ _ _ s t ev R K D B W(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
Lemma YhFn base(s t:S)ev hp top:YhFk base s ev ->table_heap_frame s t hp top -> (forall i,YhFj i ->Yj t ev i=Yj s ev i) ->YhFk base t ev.
Proof.
intros(R&Buf)Fm H;split.
- exact(YhFg _ _ _ _ _ _ _ _ _ _ _ _ s t ev hp top R Fm(fun i I=>H i(or_introl I))).
- intros i I;exact(eq_trans(H i(or_intror I))(Buf i I)).
Qed.
End ReturnReads.
End Qbx5.
Module Qbx6.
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
Import QeR QgT QZ QT QA9 QT8 Qao Qaki QmB Qs8 QaG Qql QaU QaY QQ QUk Qzs QadJ Qef QSB Qto Qcp QJ QbEC Qmn QN Qad Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhFo(ev a:word 64):=exists j,YhFj j/\ a=(ev+n2w j)%w.
Lemma YhFp ev a:YH ev ->YhFo ev a ->w2n ev<=w2n a/\(forall i,i<=232 ->~YhFj i ->a<>(ev+n2w i)%w).
Proof.
intros Fr(j&J& ->);unfold YhFj in*;split.
- rewrite frame_offset by(first[exact Fr|lia]);lia.
- intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite !frame_offset in Eq by(first[exact Fr|lia]);lia.
Qed.
Lemma YhFq {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,YhFo ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YhFp ev a Fr Watch)as(Above&Off).
assert(Free:YdBJ ev a)by(intros i I;apply Off;unfold YhFj;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YhFr {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,YhFo ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YhFq en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YhFq en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YhFs {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->forall a,YhFo ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YhFp ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;unfold YhFj;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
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
Import Qbx6 Qat QZ QA9 Qa2 QT8 Q7x QC0 Qye Qao Qaki Qql Qbm QQ QUk Qzs Qi0 Quz QSB QbEC QN QKH QR9 Qad Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnResultReads.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(YhFk(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhFt(s t:state 64 F)ev rec:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->RR s ev ->RR t ev.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YhFn _ _ _ _ _ _ _ _ _ _ _ _ base0 s t ev hp top Ls _ _).
2:{ intros i I;apply(YhFs s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero Run);exists i;auto. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply YqX;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YhFu(s t:state 64 F)p ev rec r: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->RR s ev ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->RR t ev.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YhFt s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(YhFm _ _ _ _ _ _ _ _ _ _ _ _ base0 u t ev GU _ D B Low _).
- intros k I;refine(YbP k _(YbL k 8)(Yz6 p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros i I;destruct Q as[->| ->];eapply(YhFr u t _ ev rec r Mu Fr(proj1 Iu)Push Flow);exists i;auto.
Qed.
End ReturnResultReads.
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
Import Qbm7 QbWZ Qzw QbRd Qt4 QbmL Qbx2 Qbx7 Q95 QH4 QbW Qat QZ Qa2 QbAY QbAV QU QDs QD2 Q8Z QbAC QC0 Qye Qc1 Qaa QfI QbR QaG QbI Qql QaE QUA QQ QK4 QP5 Qzs Quz Q3E QRs QbAP Qwk QbAO QgR QaA QXV Qab QrL Qbv Q4Y QeK QN Qds Qap QdY QUV Qba Qad Qn2 Qb1 Qao Q9c Ql8 Qbx5 Q84.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhFv(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YlW u parent previous ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yke,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YhFk bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygv9 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
refine(YhFu _ _ _ _ _ _ _ _ _ _ _ _ s c v YA1 parent previous o(or_introl eq_refl)Mc Fr Ic FC _ Tail Flow).
pose proof(YI _ _ _ _ Roll Mu)as Ma.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
pose proof(YhFc _ _ _ _ _ _ _ _ _ _ _ _ a parent(conj(proj1 Ja)(proj1(proj2 Ja))) (proj1(proj1 Ia)))as Ra.
pose proof(YNn a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ra0:YhFk bs pl rows n bo arr tx log builder msg fence first s a parent).
{ split;[exact Ra|intros j J;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia]. }
refine(YhFm _ _ _ _ _ _ _ _ _ _ _ _ s a c parent Ra0 _ D B _ _).
+intros key I;refine(YbP key _(YbL key 8)YoL _ a c _(proj1 Ma)Account).
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros q H;apply Keep;intros i I Eq;subst q;cbn in I;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J;unfold YhFj in J;apply Keep;intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhFw(s u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YH parent ->Ybi s parent msg ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(Ydl,u)=(None,c) ->Yer c parent previous bs pl rows n bo arr tx log builder msg fence first ->YhFk bs pl rows n bo arr tx log builder msg fence first s c parent.
Proof.
intros builder Joint Fr Parent Mu Above Ch Iu View Cu Pu Logs Fu Succ Ic.
destruct(Yf61 s u parent previous bs pl rows n bo arr tx log builder msg fence first Joint Fr Parent Iu View)as(a&b&LinkU).
assert(Site:QbAO.Yf6d u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(YfyW u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
split.
2:{ destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf6e u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
intros i I;rewrite Fields by(unfold YBe;cbn;intuition congruence).
injection View as Mem Dom Be;unfold Yj;now rewrite Mem. }
split;[exact(proj2 Ic)|exists a,b].
assert(Extra:Yvy u(Yf6f parent)).
{ destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_).
pose proof Pu as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
pose proof(Yf7p u parent previous(Yfg u parent previous Pu))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
assert(D0:QbAY.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf7h u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 Iu))Ptr Limit).
destruct(Yf7i u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQD u parent child Mu(proj1(proj1 Iu))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo addr A.
exact(YfGJ u bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]parent previous hp old fresh warm Cu(or_introl eq_refl)L tab Htab keys nodes ord cap size stride R ns Ns Lo addr A). }
intros en dst src At D S;right;right;right.
destruct(Yf7Y u en parent dst(proj1 Mu)(proj1(proj1 Iu))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7T u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(top2&Ptr' &Lo&Hi).
assert(Re:YnC en tab kk nn oo cc sz st).
{ refine(YWn u en tab kk nn oo cc sz st Ready(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists top2;split;[exact Ptr'|lia].
- intros addr A;rewrite Mem2;exact(Keep addr A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros addr A;pose proof(Yf6g parent addr Fr A).
split;[change(w2n Yy)with scratchStart;lia|unfold YGh,YtY;lia]. }
exact(Yf6j u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ a b Mu Fr Above Ch Iu LinkU Site Extra Succ).
Qed.
Theorem YhFx(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,previous)::rest) ->YkO x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL s parent previous) ->Ya u(strlit "child")child -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YhFk bs pl rows n bo arr tx log builder msg fence first s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Ygv8 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhFv s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(YgvA head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhFu _ _ _ _ _ _ _ _ _ _ _ _ s c v YuQ parent previous o(or_intror eq_refl)Mc Fr Ic FC _ Tail Flow).
exact(YhFw s u c child parent previous Joint Fr Parent Mu Above Ch Iu View Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Ic).
Qed.
End Return.
End Qbx8.
Module Qbx9.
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
Import QZ QsH QU QXn Qr6 QKU Quz QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YhFy root(start s t:S)child empty o:reached root start Yef s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Yjz,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->let x:=set_var(strlit "empty")(ValWord empty)s in exists p v,Ya x(strlit "child")child/\ ((Yj s child 160<>panSem.Word(n2w 0) /\p=Yke) \/ (Yj s child 160=panSem.Word(n2w 0) /\p=YAi)) /\ reached root start p x/\evaluate(p,x)=(o,v) /\Yl t=Yl v.
Proof.
intros At Kind Child Empty Body GoodFlow x.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as D.
assert(G:eval s YUY=Some(ValWord(n2w 1)))by(unfold YUY;cbn[eval];rewrite Kind;reflexivity).
assert(Enter:reached root start YbNo s)by(exact(reached_child _ _ _ _ _ _ D(branch_run _ _ _ s _ G))).
let other:=eval cbv delta[Yjz Yef]iota beta zeta in(match Yjz with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YUY YbNo other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNo,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))YbNp s(ValWord empty)Empty eq_refl))as ChoiceAt.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNp,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlK 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlK 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ym0 _ _ _ _(QU.Ybh x _ _(n2w 160)Cx)E)as Cell.
rewrite(proj2 create_choice_shape)in ChoiceAt.
destruct(classic(err=n2w 0))as[->|NZ].
- assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice.
exists YAi,v;refine(conj Cx(conj(or_intror(conj Cell eq_refl))(conj _(conj Choice eq_refl)))).
exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
- assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
exists Yke,v;refine(conj Cx(conj(or_introl(conj _ eq_refl))(conj _(conj Choice eq_refl)))).
+intro Z;assert(Z0:Yj s child 160=panSem.Word err)by exact Cell;congruence.
+exact(reached_child _ _ _ _ _ _ ChoiceAt(branch_run _ _ _ x _ T)).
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
Import Qbx9 Qbx2 Qat QZ QA9 Qag Qa2 QU QXn Qcl Qcw Qr6 Qye Qaa Qao Qcd Qbz QaG QKU QQ Quz QJ Qab QN Qds QcE Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(YhFk(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example release_keys:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)YmO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_dispatch_reads(en s last:S)result parent prev child empty:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcw.finish_body en Yef s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) -> (forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child -> ((Yj s child 160<>panSem.Word(n2w 0) /\p=Yke) \/ (Yj s child 160=panSem.Word(n2w 0) /\p=YAi)) ->reached Qcw.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yjz,s)=(r,t) /\ ((r=None/\evaluate(Yjx,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yjz Yjx,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhFy Qcw.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as O.
pose proof(YhFl _ _ _ _ _ _ _ _ _ _ _ _ base0 v t parent Frame O)as R.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact R].
pose proof Fr as(Pf&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
assert(Keep:forall q,w2n q<>w2n parent ->memory last q=memory t q).
{ intros q Off.
refine(YhB Yjx t q(proj1 Mt)_(Yjx,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax7 as(Calls&Glob&Checked).
apply(YCR _ _ _ _ _ _(proj1 Mt)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Checked).
intros i[<-|[]]Eq.
rewrite Eq,(proj1 WORD_ADD_0)in Off;lia. }
destruct(evaluate_invariants _ _ _ _ Release)as(D&_&B&_).
refine(YhFm _ _ _ _ _ _ _ _ _ _ _ _ base0 t last parent R _ D B _ _).
- intros k I;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_keys _ I)t last _(proj1 Mt)Release).
- intros;apply Keep;lia.
- intros i I;unfold YhFj in I;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End QbxA.
Module QbxB.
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
Import Qbgk QbsU Qbge QbQw Q7c Qt4 Qbx8 QbxA Qbx2 Q9c Qbiu QXe Qat QZ Qaa QaG QbI Qql Qn2 QQ QK4 QP5 Qcp Qab QaQ QN QdY Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFz(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->YlW s parent prev ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh6m head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygk4 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMJ child a Fc(or_intror L)))).
assert(St:Ya6 mid child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygk6 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAO s en mid bs tx msg(YzK s en bs tx msg Frame)Replay(YRv s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfh bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-.
exact(Ygk7 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygk7 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
refine(YhFl _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(Yjm mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
enough(Lost:YhFk bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
exact(YhFv bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok).
Qed.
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
Import Qzw QbRd Qbiy Q95 QbW Qat QZ QU Qc1 QfI QaG QbI Qql QQ QK4 QP5 Qzs Quz QXV Qab QrL Qbv QeK QN QSd Qds QdY.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhG0 {F}(head s u v:state 64 F)child rec parent previous kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL s parent previous) ->Ya u(strlit "child")child ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(None,v) ->YxJ v scratchStart(w2n previous).
Proof.
intros builder G M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Off Size Which Arm.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
exact(Ygp5 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf).
Qed.
End QbxC.
Module QbxD.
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
Import Qat QZ Qa2 Qye Qaa Qao Qcd Qbz QaG QQ QJ QN QSd Qds Qco Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section ReturnCopy.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Variable base0:state 64 F.
Local Abbreviation RR:=(YhFk(F:=F)bs pl rows n bo arr tx log builder msg fence first base0).
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)YmO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)YmO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhG1(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YE s ev ->w2n rec+104<=w2n ev ->YxJ x scratchStart(w2n rec) ->evaluate(Ys8,x)=(None,s) ->evaluate(Yjx,s)=(r,t) ->RR x ev ->RR t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yddk x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhFm _ _ _ _ _ _ _ _ _ _ _ _ base0 x t ev Gi _(eq_trans Dom Dx) (eq_trans Be Bx)_ _).
- intros k I;rewrite Keys by exact I.
exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros i I;unfold YhFj in I;unfold Yj;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
End ReturnCopy.
End QbxD.
Module QbxE.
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
Import QbxD Qbx2 Qat QA9 Qag QU Qcl Qcw Qr6 Qye Ql8 Qao QaG QKU QQ Qzs Quz QJ QN QBl QSd QcE Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Reads.
Context(bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Variable base0:state 64 HostMemory.HostMemory.
Local Abbreviation RR:=(YhFk(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first base0).
Lemma YhG2(en s last:S)result parent prev kind:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcw.finish_body en Yef s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) -> (forall p v,(p=Yke \/p=YlQ) ->evaluate(p,s)=(None,v) ->YxJ v scratchStart(w2n prev)) -> (forall p v o,(p=Yke \/p=YlQ) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->RR v parent) ->RR last parent.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yjz,s)=(r,t) /\ ((r=None/\evaluate(Yjx,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yjz Yjx,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=Yke \/p=YlQ) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yke;now split;[left|].
- exists YlQ;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YhG1 _ _ _ _ _ _ _ _ _ _ _ _ base0 u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(Account p u None Which Arm(or_introl eq_refl))).
Qed.
End Reads.
End QbxE.
Module QbxF.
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
Import Qbm7 QbxC Qzw QbRd Qt4 Qbx8 QbxE Qbx2 QXe Qat Qcw QaE QQ QbRh QN Qbx5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhG3(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ysr x en child rec parent prev kind message rest ->YkO x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg7s bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z parent.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(YhFl _ _ _ _ _ _ _ _ _ _ _ _ en last z parent(eq_sym End)_).
refine(YhG2 _ _ _ _ _ _ _ _ _ _ _ _ en en u last result parent prev kind Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhG0 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhFx bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
Qed.
End Return.
End QbxF.
Module QbxG.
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
Import Qbc9 Qbx6 Qbx2 Qat QZ Qaa Qao QaG Qql Qbm QQ Qcp QN QKH Qbc8 Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhG4(base0 s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJG,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YhFk bs pl rows n bo arr tx log builder msg fence first base0 s ev ->YhFk bs pl rows n bo arr tx log builder msg fence first base0 t ev.
Proof.
intros builder M Fr Ix Run Flow R.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgXd s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
assert(Sx:Ya6 x ev rec).
{ split;[unfold YE;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1 push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
refine(YhFl _ _ _ _ _ _ _ _ _ _ _ _ base0 z t ev End _).
refine(YhFm _ _ _ _ _ _ _ _ _ _ _ _ base0 s z ev R _(eq_trans D Dx) (eq_trans B Bx)W _).
- intros k I;rewrite<-G;apply Keys;apply List.in_or_app;right;apply List.in_or_app;now left.
- intros i I;unfold Yj;rewrite(YhFr x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow _(ex_intro _ i(conj I eq_refl))).
unfold YhFj in I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by lia;lia.
Qed.
End QbxG.
Module QbxH.
Import QcR QdV.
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
Import Qtn Qbj4 Qbgk Qbx1 QoD Qbse Qzw Qbge QbQw QdU Q7c QJN Qbx8 QbxG QbxA Qbgd Q9c Qbiu QXe QbOW Q95 QbW Qat Qb1 QZ QT QA9 QC0 Qcw Ql8 Qan Qaa QaG Qql QaE QQ QK4 QP5 Qa9 Qai QJ Qab QaS QrL Qbv QaQ QN Qds QG Qbc8 Qd2 Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhG5 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yu8 s child rec ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Yh71 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
refine(YhFl _ _ _ _ _ _ _ _ _ _ _ _ s last z parent(eq_sym End)_).
refine(creation_dispatch_reads _ _ _ _ _ _ _ _ _ _ _ _ s s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgjT s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgpC s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(YfyX x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Pm:Ybi mid parent msg).
{ pose proof(proj2(Replay(head_reads s bs pl rows n bo arr tx log builder msg fence first(conj(proj1 Joint)(proj1(proj2 Joint))))))as Keep.
unfold Ybi,Y8 in Parent|- *;unfold Yj in Keep,Slot;rewrite !Slot,!Keep by(auto;lia);exact Parent. }
pose proof(Y9e x child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]Cx(or_introl eq_refl)Px Mx Fr Above Name Ix Own Fl)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mx)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head x c child parent prev bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Above Name Ix Pl Bo Gx Sites Succ)as(_&Ic&Fields).
enough(Lost:YhFk bs pl rows n bo arr tx log builder msg fence first mid y parent).
{ split;[exact(proj1 Lost)|intros i I;rewrite(proj2 Lost i I);apply Slot;lia]. }
refine(YhG4 mid c y parent prev o bs pl rows n bo arr tx log buf msg fence first(YI _ _ _ _ Succ Mx)Fr Ic Tail Ok _).
refine(YhFw bs pl rows n bo arr tx log buf msg fence first mid x c child parent prev Jm Fr Pm Mx Above Name Ix _ Cx Px Own Fl Succ Ic).
now rewrite MemX,Dom,Byte.
Qed.
End QbxH.
Module QbxI.
Import QcR QdV.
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
Import QLn Qbm7 Qbgk QbsI QoD QbsU Qzw Qbge QdU Qb3 Qt4 QbxB QbxF QbxH Q9c QXe QcM Qat QZ QT Qcw Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qd2 Qad Qbx5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhG6 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first ->YcD bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YE in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcD bs tx msg fence first s child).
{ refine(Yggx bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhG5 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhG7 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first -> (kind=n2w 2 ->YcD bs tx msg fence first before child/\Yj before child 112=panSem.Word message) ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s z parent.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ refine(YhG3 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YE in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
destruct(classic(YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhG6 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6L start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhFz before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh6n head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End QbxI.
Module QbxJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Qve QcM Qgi Qhv QbR QaG Qbd Qbv QN Qa3 QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YhG8(start s y:S)child rec parent prev rest:YbX start s ->YUU start y ->YaI s child rec((parent,prev)::rest) ->YE y parent ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) ->Yd9 s y parent prev -> (exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n(Y8(memory s)rec 56)<=w2n fp) -> (forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory s(parent+n2w i)%w) ->YbX start y.
Proof.
intros(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&_&PBuf) (p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1) (E&R&Chain)A Cur Obs(fp&Fp&Upper)Keep.
unfold YE in Ec,E,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YE in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(Ymq _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind msg xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
destruct(YqF _ _ _ _ _ NP)as(Links&_).
pose proof(Yqp s y parent prev _ _ SpP Links Obs)as Sy.
pose proof(Ymq _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists parent,prev,rest,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1 _))))).
destruct(Yfyh _ _ _ _ _ _ _ PBuf)as(Lo&Len&Fit&_&Tail).
split.
- exists fp;split;[exact Fp|].
assert(H:forall i,i=24 \/i=32 \/i=40 ->Y8(memory y)parent i=Y8(memory s)parent i).
{ intros i I;unfold Y8;now rewrite Keep. }
rewrite !H by tauto;lia.
- exists fp;split;[exact Fp|].
eapply Yfyf;[|exact Upper].
eapply Yfyg;[|exact Tail].
intros a I;apply Obs;exact(Yfym _ _ _ _ _ _ NP I).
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
Import SourceSemantics Parameters.
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc1 Qr6 QEN Qjk QrP Qsu Qbz Qco QJ Qcw Qada Qcl Qag.
Lemma YhG9 {F} root(start:state 64 F)key sh e q(s t:state 64 F)tag exn:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception tag exn),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(Exception tag exn),u) /\globals t=globals u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YhGA {F} name key tail(s t:state 64 F)w tag exn:Ya s key w ->evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(Exception tag exn),t) ->evaluate(tail,set_global name(ValWord w)s)=(Some(Exception tag exn),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Example creation_prefix_keeps_cont:keeps_key(strlit "cur_cont")Ynd YcA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGB {F}(s t:state 64 F)kind:Ya s(strlit "kind")kind ->kind<>n2w 2 ->evaluate(YcA,s)=(None,t) ->t=s.
Proof.
intros K NZ E;unfold YcA in E;cbn[drop_declarations Yh guestFn_finish_child body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Off:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Off in E;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Theorem YhGC {F} (s t:state 64 F)child rec parent previous kind msg tag exn:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjd s rec parent previous kind msg -> (kind=n2w 2 ->forall en:state 64 F,reached finish_body s YcA en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->Yfs YcA en(rec+n2w 8)%w) ->evaluate(Yh guestFn_finish_child,s)=(Some(Exception tag exn),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) \/FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YhG9 _ _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YhG9 _ _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YhG9 _ _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YhG9 _ _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFv st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YhG9 _ _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcA in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(YcA,entry))as[r mid]eqn:Pre in Body';destruct r as[v|].
{ injection Body' as ->End;left.
assert(G:globals t=globals mid)by congruence;rewrite G,(Yap _ _(proj2 active_writer_table)(YcA,entry)Code creation_prefix_keeps_cont _ _ Pre);exact Rec. }
right.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymr(strlit "rec")YcA eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymr(strlit "parent")YcA eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ destruct(decide(kind=n2w 2))as[Create|Ord];[|rewrite(YhGB entry mid kind K Ord Pre);exact Prev].
unfold Yj;rewrite(YhB YcA entry(rec+n2w 8)%w Code(ParentSlot Create entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (YcA,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YhGA _ _ _ mid _ _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YFv pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6B st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbxK.
Module QbxL.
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
Import QPR Qr6 Qao SiteTracker QbR1 QJ QQ QT QN QY Qzs Qag ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QaI Qah Qbr Qcw QG Qa5 QaR QaP FrameIterationWork.
Import QTG Qae Q4i Qjk Qab.
Import lemmas.
    Import Qaw QoB QcP Qav Qag.
  Lemma YhGD {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(YcA,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "frame_mem_ptr")=FLOOKUP(globals sn)(strlit "frame_mem_ptr").
Proof. intros C E;refine(Yap _ Yg5k _(YcA,sn)C _ r mid E);vm_compute;reflexivity. Qed.
Lemma YhGE {F}(sn mid:state 64 F)cap:code sn=Yi ->Yek cap(globals sn) ->evaluate(YcA,sn)=(None,mid) ->Yek cap(globals mid).
Proof.
intros C O E;refine(Y0O YcA sn mid cap None C _ _ _ O E Logic.I);[vm_compute;reflexivity|vm_compute;reflexivity|].
intros k I;revert k I;apply(forallb_forall(fun k=>keeps_key k(fun _=>true)YcA));vm_compute;reflexivity.
Qed.
  Import QiV.
    Import QRk Qke Qlq QfT QcS.
  Definition YhGF(p:prog 64):=match p with|Seq(Assign Global k(Var Local x))_=>bool_decide(k=strlit "ev") &&bool_decide(x=strlit "parent") |_=>false end.
Example creation_rest_heap_checks:forallb(YaG YhGF Qke.writer_family)(functions guestAst)=true/\ forallb(YaG YhGF YjP)(functions guestAst)=true/\ excludes_site YhGF YjP Ygu=true/\ YhGF QG.entry_call=false/\YhGF(Seq Ygu YoI)=false/\ YhGF YNh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhGG input ctxt s0 k fin sn mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcw.finish_body fin ->lreach(Yh guestFn_finish_child)fin YcA sn ->evaluate(YcA,sn)=(None,mid) ->exists hp,Yn mid hp/\w2n hp<=scratchStart.
Proof.
intros D start Hit Lsn Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct creation_rest_heap_checks as(Writers&Init&First&Entry&Main&Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _(Yfrw fin sn mid Lsn Run)))as At.
destruct(Ydad start mid YhGF YNh M(Yab _ _ _ D)Writers Init Entry Main First Obs At)as(hp&H&_&Bound&_).
exists hp;exact(conj H Bound).
Qed.
  Import Qb5i Q2i QQ3 Qcd.
Lemma YhGH f:YAY f=finish_stack ->f=strlit "stack_push".
Proof.
unfold YAY;destruct(Yesu f);[discriminate|];destruct(Ydx Yesr f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "memcpy"));[discriminate|];destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhGI f:YAY f=finish_copy ->f=strlit "memcpy".
Proof.
unfold YAY;destruct(Yesu f);[discriminate|];destruct(Ydx Yesr f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|].
destruct(bool_decide(f=strlit "memcpy"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|].
destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
Lemma YhGJ f:YAY f=finish_exception ->f=strlit "frame_exception".
Proof.
unfold YAY;destruct(Yesu f);[discriminate|];destruct(Ydx Yesr f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"));[discriminate|].
destruct(bool_decide(f=strlit "frame_exception"))eqn:B;[intros _;exact(proj1(bool_decide_spec _)B)|discriminate].
Qed.
  End QbxL.
Module QbxM.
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
Import Qt4 QXe QcM QbW QgB QT QA9 Qag Qa2 QfX Qhj Qcw QbxK QBv Qye Qaa QbL Qao QaG QbxL QQ QCH ProtectedGlobal Qcp QJ Qab Qbv QN Qa3 Qf0 Qaz Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation key:= (strlit "frame_mem_ptr").
Definition YhGK(p:prog 64):=forall(s t:S)ex,code s=Yi ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Lemma YhGL k sh e p:YhGK p ->YhGK(Dec k sh e p).
Proof.
intros IH s t ex C Run.
destruct(YhG9 _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(x&u&_&_&Body&G).
rewrite G;exact(IH(set_var k x s)u ex C Body).
Qed.
Lemma cursor_seq p q:@ProtectedGlobal.global_frame key HostMemory.HostMemory p ->YhGK q ->YhGK(Seq p q).
Proof.
intros K IH s t ex C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:E in Run.
- injection Run as -> ->;exact(K _ _ _ C E).
- rewrite(IH u t ex(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Run);exact(K _ _ _ C E).
Qed.
Lemma YhGM:YhGK Qcw.finish_body.
Proof.
change(YhGK(Yh guestFn_finish_child));rewrite finish_body_shape.
do 11 apply YhGL.
apply cursor_seq;[exact(fun s t r C E=>YhGD s t r C E)|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq;[apply elementary_globals;vm_compute;reflexivity|].
apply cursor_seq.
- refine(YbP _ _(YbL key 14)_ _);vm_compute;reflexivity.
- change(YhGK Yjx);intros s t ex C Run.
exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)s t ex C Run).
Qed.
Lemma YhGN: @ProtectedGlobal.global_frame key HostMemory.HostMemory YxA.
Proof. refine(YbP _ _(YbL key 8)_ _);vm_compute;reflexivity. Qed.
Lemma YhGO {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya6 t ev rec ->evaluate(YxA,s)=(None,t) ->YE s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ forall i,i=24 \/i=32 \/i=40 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros j H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
Qed.
Lemma YhGP(start x en z y:S)child rec p r kind m tail:YbX start x ->Ysr x en child rec p r kind m tail ->YkO x en ->mapped en -> ((exists rv,evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z) \/exists ex h u,evaluate(Qcw.finish_body,en)=(Some(Exception(strlit "EvmErr")ex),z) /\ Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->exists fp,FLOOKUP(globals y)key=Some(ValWord fp) /\w2n(Y8(memory x)rec 56)<=w2n fp.
Proof.
intros(c&rc&rest&rt&st& ((Ec&Rc&_) &_) &_&Sp&_&_&_&old&Fp&PBuf) ((E&R&Chain) &_&_&Fr&Lo&Gap&_&_&_&_&Cur&_) (High&Keys&_)M[(rv&Call&End)|(ex&h&u&Call&H&Catch&U)].
- exists(Y8(memory x)rec 56);split;[|lia].
rewrite(f_equal globals End:globals y=globals z),(proj1(Yg7j en z rec rv(proj1 M)Cur Call)).
unfold Y8;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yo by(pose proof(w2n_lt child);lia);lia.
- unfold YE in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(Ymq _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(Yfyh _ _ _ _ _ _ _ PBuf)as(_&_&_&Bound&_).
exists old;split;[|exact Bound].
assert(C:code h=Yi)by(rewrite(f_equal code H:code h=code z);exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))).
rewrite(f_equal globals U:globals y=globals u),(YhGN h u None C Catch),(f_equal globals H:globals h=globals z), (YhGM en z ex(proj1 M)Call),Keys by(cbn;tauto);exact Fp.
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
Import Parameters.
Import SourceSemantics.
Import Qkx QbsE QbY3 QoD Qzw Qt4 QbxJ QbxM Qbgd QXe QcM QZ QgB Qfb Qcw Qge Ql3 Qaa Qcn FrameIterationWork Qa5 QaE QaR QQ QbF Qb9 Qcp QJ Qab Qbv QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhGQ(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbX start x ->YUU start y ->w2n msg+176<=scratchStart ->Yh68 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->G en ->YkO x en ->Ysr x en child rec p r kind m tail ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->forall i,i=24 \/i=40 ->Yj z p i=Yj en p i) ->YbX start y.
Proof.
intros M Gx Lx Fit Before After Low Addr Bank Next Small Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(Yps x mid en(Ynk x mid Eq) (Yps mid ep en Prot(Ynk ep en Same)))as Protection.
destruct(Y0n start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Cursor:exists fp,FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n(Qbv.Y8(memory x)rec 56)<=w2n fp).
{ refine(YhGP start x en z y child rec p r kind m tail Bank Parent Protection Me _).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- left;exists rv;exact(conj Call(eq_trans End Back)).
- right;exists exn,h,u;exact(conj Call(conj H(conj Catch(eq_trans End U)))). }
assert(Return:forall result,evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yl y=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->YbX start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&Len&_).
assert(St:Ycp y).
{ pose proof Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
pose proof(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as Cells.
destruct(YgjU en z y p r bs tx msg fence first Small(YI _ _ _ _ Call Me)St Suffix Exit)as(((Act&Cur&Stack) &Obs&_) &_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
refine(YhG8 start x y child rec p r tail Bank Next Chain Act Cur _ Cursor _).
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt p);lia)|];lia.
- intros i I;change(Yj y p i=Yj x p i).
transitivity(Yj z p i).
+destruct Suffix as[Ez|(h&u&H&Catch&U)].
*exact(f_equal(fun st:S=>Yj st p i)Ez).
*assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Call Me)).
assert(StU:Qcp.Ya6 u p r).
{ change(Qcp.Ya6(Yl u)p r);rewrite<-U;exact(conj Act(conj Cur Stack)). }
exact(eq_trans(f_equal(fun st:S=>Yj st p i)U) (eq_trans(proj2(proj2(YhGO h u p r Mh Fr Gap StU Catch))i I) (f_equal(fun st:S=>Yj st p i)H))).
+transitivity(Yj en p i).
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
End QbxN.
Module QbxO.
Import QcR QdV.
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
Import QLn Qbm7 Qbbq Qbjw Qbsi Qbsj QoD Qzw Qjv Qbfw Qt4 Qbx4 QbxI QcM Qat QT Qan Qcn FrameIterationWork Qa5 QaE QaR QQ Qa9 Qac Qai QJ QY QN QG Qd2.
Import Qkx QbxN Qbx5 QXe QgB Qcw Qge Ql3 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhGR input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->YeW bs tx msg fence first pre ->YUU start post ->w2n msg+176<=scratchStart ->evaluate(YR,dec_clock pre)=(None,post) ->Yan Yaq post=true ->YbE(dec_clock pre)post j ->YbX start post/\Yuv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Next Small Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh76 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
enough(Callbacks: (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock pre)Ybq mid ->Yl mid=Yl pre ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->G en ->YkO pre en ->Ysr pre en child rec p r kind m tail ->evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YhFk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first en z p)).
{ assert(Y:YbX start post).
{ refine(YhGQ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Before After Low Addr Bank Next Small Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj2(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
split;[exact Y|].
refine(YhFi start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Before After Low Addr Bank Y Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
exact(proj1(Callbacks mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow)). }
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh75 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yhg pre mid en tx msg(YgP pre mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Calls.
refine(YhG7 input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgWV pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End QbxO.
Module QbxP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ Qnn Qaa Qao QfI QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Definition YQz(ev rec p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Theorem YhGS {F}(x y:state 64 F)ev rec:YH ev ->YcC y ev rec -> (forall p,YQz ev rec p ->memory y p=memory x p) -> (forall b len,YcK y ev b len ->YcK x ev b len) /\ forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Kp.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold YQz;rewrite Off by lia;lia).
assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w c) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold YQz;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold YQz;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold YQz;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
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
Import Parameters.
Import SourceSemantics.
Import QbxP QbW QgB Qag QfX Qhj Qaa QbL Qao QaG QQ Qcp QN Qf0 Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhGT(ev rec p:word 64):=YQz ev rec p \/w2n p=w2n ev+8 \/w2n p=w2n ev+232.
Lemma YhGU {F}(s t:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya6 t ev rec ->evaluate(YxA,s)=(None,t) ->YE s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ forall a,YhGT ev rec a ->memory t a=memory s a.
Proof.
intros Ms Fr Gap Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YoS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
refine(conj A(conj C _)).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros p H;unfold YhGT,YQz in H;apply Keep;split;[|intro Eq;apply(f_equal w2n)in Eq;lia].
intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
End QbxQ.
Module QbxR.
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
Import Q95 QbbW QZ QU Ql8 Qao QfI Qql QUA Qey QQ QXV QeK QN QbAD QbAE QbSn QbdP QbOZ QblJ QlS Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGV(u t:S)parent(hp:word 64):Prop:= (forall b len,YeP t parent b len ->YeP u parent b len \/w2n hp<=w2n b) /\ exists l,Yj u parent 88=panSem.Word l/\Yj t parent 88=panSem.Word l/\ forall top,Yn t top ->YgCD u t l(w2n hp)top.
Theorem YhGW(u t:S)cursor child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcC u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(Ydl,u)=(None,t) ->Yfyb u ->Yn u cursor ->YhGV u t parent cursor ->Ygss u t bs tx msg fence first parent cursor.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run Big H(Del&l&Slot&End&Origin).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf66 u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgVe u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
assert(cursor=hp)by(unfold Yn in H;rewrite Ptr in H;now injection H);subst cursor.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:YgV t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YrP u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf62 u t None _ _(proj1 M)Run);cbn;auto. }
split;[exact Del|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as<-.
destruct(Origin top P data cap Data Size Small)as[(D0&C0)|(Low&Fit&Wide&Large)].
- left;auto.
- right;split;[exact Low|split;[exact Wide|]].
destruct Large as[Large|Tiny].
+exact(proj2(YgbB u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap) (proj1 L)Post Low ltac:(lia)Fit)).
+exfalso;destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d&_&_&Q& (W&_) &_) &_).
rewrite Slot in Q;injection Q as<-.
exact(Big parent(proj1(proj1 I))l d Slot W Tiny).
Qed.
End QbxR.
Module QbxS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbvr Qbfw Qgi Qnn Qaa QbR QaG QbF Qbd QAk Qcp QN Qa3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbvt Qbgd QbxQ QbxP Qt4 QQ Qao Qad Qb9 Q3U QbxR Qab Qfb QgB.
Definition YhGX(s z:S)ev(hp:word 64):Prop:=forall b len,YcK z ev b len ->YcK s ev b len \/w2n hp<=w2n b.
Lemma YhGY(s z:S)ev hp last:Yn z last ->YhGV s z ev hp ->YhGX s z ev hp.
Proof.
intros Hp(Del&v&Pre&Post&Vec)b len[I|(l&cap&Slot&Data&Size&Small&Low&Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec last Hp b cap Data Size Small)as[(D&C)|(Above&_)];[|now right].
left;right;exists v,cap;auto 8.
Qed.
Lemma YhGZ(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Yv6 start s bs tx msg fence first ->Yv6 start t bs tx msg fence first ->YaI s child top((ev,rec)::tail) ->YkO s en ->YeW bs tx msg fence first s ->Ysp s ->Yn s hp ->w2n msg+176<=scratchStart ->mapped z -> (Yl t=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl t=Yl u) ->YJm en z ev rec bs tx msg fence first ->YhGX s z ev hp ->Ysp t.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR) (((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt) &_)Current(High&_)Read Old Hp Low M End Exit Origin.
pose proof(proj1 Post)as(E&R&_).
destruct(YaM _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycp t).
{ exists e,q;exact(conj Fr(conj(YcS t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
destruct(YgjU en z t ev rec bs tx msg fence first Low M St End Exit)as((New&Obs&_) &_).
pose proof New as(A&B&_);unfold YE in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YE in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymq s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((l&X0) &_).
refine(ordered_pop s t c r ev rec tail root stack bs tx msg fence first hp Current Nest(proj1(proj2 X0))Old Read(CR c r _ Current)Hp New _ _).
- pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
pose proof(YcS t ev rec Post).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros a(Hit&Diff);rewrite(Obs a(conj Hit Diff));apply High.
destruct Hit as[(i&I& ->)|Above];[rewrite Yo by lia|];lia.
- intros b len Alloc;apply Origin.
refine(proj1(YhGS z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya6 u ev rec)by(change(Ya6(Yl u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhGU h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
Qed.
End QbxS.
Module QbxT.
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
Import QX2 Qbm7 QbxQ QZ QgB QfI QaG QQ QbF Qcp Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition return_view(s:S)ev rec:Prop:=exists(z:S)l,YcC z ev rec/\Yj z ev 88=panSem.Word l/\YDI z ev rec l/\ forall a,YhGT ev rec a ->memory z a=memory s a.
Lemma YhGa(s t:S)ev rec: (forall a,YhGT ev rec a ->memory t a=memory s a) ->return_view t ev rec ->return_view s ev rec.
Proof.
intros Keep(z&l&F&Slot&Bank&Words).
exists z,l;refine(conj F(conj Slot(conj Bank _)));intros a W;rewrite Words,Keep by exact W;reflexivity.
Qed.
Lemma YhGb(start y z:S)bs pl rows n bo arr tx log buf address msg fence first lo:YBB bs pl rows n bo arr tx log buf address msg fence first lo start y -> (Yl y=Yl z \/exists(h u:S),mapped h/\Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl y=Yl u) ->forall ev rec,YE z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros(((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YE z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\ forall a,YhGT e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YE;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya6 u e r)by(change(Ya6(Yl u)e r);rewrite<-Y;exact St).
destruct(YhGU h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YE;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YE in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
End QbxT.
Module QbxU.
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
Import QcC Qb4n Qfk QbWZ QbSK QFt Qat QZ QbQy Qnn QaG QaE QxQ QN Qar Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhGc(x y:state 64 F)ev:Prop:= (forall b len,YcK y ev b len ->YcK x ev b len) /\ forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Lemma YhGd(en u:state 64 F)ev hp stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YE en ev ->YE u ev ->table_heap_frame en u hp stop -> (forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) -> (exists ws item,Yaz en ws item) ->YhGc en u ev ->Good en ->Good u.
Proof.
intros Before After A Ev Step Keep(ws&item&Old) (Alloc&Header) ((Logs&Active) &Clear&Capacity).
pose proof Step as[Ptr Hb Align Span BG TG D B0 Words].
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;now right).
assert(Id:forall e,YE u e ->e=ev).
{ intros e Ae;change(YE u ev)in Ev;unfold YE in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
exact(YtW en u bs tx msg fence first owns hp stop R Step).
- intros e Ae;rewrite(Id e Ae).
destruct(YMC en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y5U u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+exact(Yxr en u hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Step J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(w&q&b&len&c&k&Cache&Hit&Rest).
assert(New:Yaz u ws item).
{ destruct Old as(h&H&Al&Max&Low&R).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj Low _)))).
refine(YiR en u _ stop ws item R(proj1 Span)_ D B0 _).
- apply Keep;now left.
- intros b0 n0 p Seg Fit;apply Words.
pose proof(YlB en _ ws item Low R b0 n0 Seg)as(_&_&End).
unfold YA in Fit;lia. }
destruct(live_cache_unique u ws item w q New Cache)as(-> & ->).
apply(Clear ev A);exists ws,item,b,len,c,k;exact(conj Old(conj(Alloc b len Hit)Rest)).
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End QbxU.
Module QbxV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbxP QbxU QZ Qaa Qao QfI QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Definition YhGe(ev rec l p:word 64):=w2n rec+104<=w2n p/\ w2n p+8<=w2n l+24/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136.
Lemma YhGf {F}(x y z:state 64 F)ev rec l:YH ev ->YcC z ev rec ->Yj z ev 88=panSem.Word l -> (forall p,YQz ev rec p ->memory z p=memory y p) -> (forall p,YhGe ev rec l p ->memory y p=memory x p) ->YhGc x y ev.
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (v0&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Slot0 Post Kp.
rewrite Slot0 in Read;injection Read as<-.
specialize(Head l Slot0).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Read:Yj y ev 88=panSem.Word l).
{ unfold Yj;rewrite<-Post by(unfold YQz;rewrite Off by lia;lia);exact Slot0. }
assert(InitY:Yj y ev 136=panSem.Word tab).
{ unfold Yj;rewrite<-Post by(unfold YQz;rewrite Off by lia;lia);exact Init. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;unfold YhGe;rewrite Off by lia;lia).
assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w c) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;unfold YhGe;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;unfold YhGe;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite InitY in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;unfold YhGe;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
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
Import QbSn QaMf QZ QT Qag QU Qcl Ql8 Qao QaG QaP QdM QQ Q0O QBW Qac Qaf QbAG QJ QbD Qab Qaj QlN QmX QaMY QN QaT Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YhGg {F}(start s t:state 64 F)parent hp l(P:footprint):mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall a,P a ->w2n a+8<=w2n hp \/w2n parent<=w2n a) ->P(parent+n2w 88)%w ->reached Ydl start Yo0 s ->Yje s parent P ->Yj s parent 88=panSem.Word l ->evaluate(Yo0,s)=(None,t) ->forall stop,Yn t stop ->YgCD s t l(w2n hp)stop.
Proof.
intros M Fr Ev Hp Limit Band Pub At Initial Slot Run.
set(I:=fun u:state 64 F=>Yje u parent P/\Yj u parent 88=panSem.Word l/\ forall h,Yn u h ->YgCD s u l(w2n hp)h).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data(Owned&L&Keep);pose proof(f_equal fst Data:memory y=memory x)as Mem.
split;[exact(Yf6D x y parent P Mem Owned)|split;[unfold Yj;now rewrite Mem|]].
intros h H;unfold Yn in H;rewrite(f_equal snd Data:globals y=globals x)in H.
apply(YgCF s x y l _ h h(Keep h H)(N.le_refl _));intros;unfold Yj;now rewrite Mem. }
enough(Post:I t)by exact(proj2(proj2 Post)).
refine(YbMj Ydl start I Yaaj YKL Same eq_refl _ s None t At(conj Initial(conj Slot(fun h _=>YgCE s l _ h)))Run Logic.I).
unfold YKL,Yaai;cbn[fst snd];apply YbMc.
- apply YbMg;[exact Same|reflexivity|].
intros x body ls rt r z Site(Owned&SlotX&Origin)Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydl start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf6C start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yf6A en z parent entry cursor rv P Mx Fr H Hi ltac:(intros a Read;specialize(Band a Read);lia)Pub Owned Earg Lg Body)as(Post&Cells).
split;[exact Post|split].
*unfold Yj;rewrite(Cells _ Pub);exact SlotX.
*intros stop Pt.
refine(YgCG s en z parent l(w2n hp)cursor stop(fun _=>False)entry rv Mx Fr Earg Lg SlotX Ord _(Origin cursor H)Pt Body).
destruct Owned as(l0&data&n&cap&L&V&Low&Gap&Pos&Fit&Span&_).
rewrite SlotX in L;injection L as<-.
exists data,n,cap;refine(conj H(conj Hi(conj V(conj Pos(conj Fit(conj Low(conj Gap(conj Span _)))))))).
intros a Bad;contradiction.
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(YnQ 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YDy F _ Yx(fun _=>false)_ _ _ x z r(YJ _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End QbxW.
Module QbxX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkh QZ QT QU Q37 QDs QD2 Qaa Qao QQ Qac Qab QlS QN QCC QbAE Qae QlP QT7 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Theorem YhGh {F}(s t:state 64 F)ev tab keys nodes ord cap size stride hp rv:mapped s ->YH ev ->Ya s(strlit "dst")tab ->YnC s tab keys nodes ord cap size stride ->YsN tab keys nodes ord ev stride cap ->Yj s ev 136=panSem.Word tab ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) -> (forall base len,YeP t ev base len ->YeP s ev base len \/w2n hp<=w2n base) /\ (forall a,w2n tab+88<=w2n a ->memory t a=memory s a).
Proof.
intros M Fr Dst R(O1&O2&O3&O4&O5)Pub H Al Max Run.
set(P:=fun x:state 64 F=> (forall base len,YeP x ev base len ->YeP s ev base len \/w2n hp<=w2n base) /\ (forall a,w2n tab+88<=w2n a ->memory x a=memory s a) /\ exists h,Yn x h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy).
enough(Post:P(Yl t))by exact(conj(proj1 Post)(proj1(proj2 Post))).
refine(YbkQ s P(proj1 M)_ t rv Run _).
2:{ split;[intros;now left|split;[intros;reflexivity|exists hp;exact(conj H(conj Al(conj(N.le_refl _)Max))) ]]. }
intros entry finish v At Set_(Origin&Old&cursor&Ptr&A&Gain).
destruct(YbkW s entry tab(proj1 M)Dst At)as(caller&key&val&_&T&K&V&_).
pose proof(Yf6q s entry tab keys nodes ord cap size stride M Dst R At)as Re.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Keep:forall a,w2n tab+88<=w2n a ->memory finish a=memory entry a).
{ intros a Above;apply(Yf5T entry finish tab keys nodes ord key a cap size stride(Word val)v Re Me T K V Set_); [change(w2n Yy)with scratchStart;lia|unfold YGh,YtY;repeat split;right;lia]. }
assert(High:w2n tab+88<=w2n(ev+n2w 136)%w)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Slot:Yj entry ev 136=Word tab)by(unfold Yj;rewrite<-Pub;exact(Old _ High)).
assert(Slot':Yj finish ev 136=Word tab)by(unfold Yj;rewrite Keep by exact High;exact Slot).
split.
- intros b len Seg.
destruct(Ygrm entry finish tab keys nodes ord key ev cursor cap size stride(Word val)v Re Me T K V Set_ Ptr Slot Slot' b len Seg)as[Prev|New];[exact(Origin b len Prev)|right;lia].
- split.
+intros a Above;exact(eq_trans(Keep a Above)(Old a Above)).
+destruct(Yf65(Yh guestFn_htab_set)entry finish cursor _ ltac:(vm_compute;reflexivity)Me Ptr A(proj2 Gain)Set_ Logic.I)as(top&Pt&Aligned&Span).
exists top;refine(conj Pt(conj Aligned _));lia.
Qed.
End QbxX.
Module QbxY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbSn QZ QT QU Ql8 Qao QaG QaP QQ QJ Qab QmX QN QaT Qae Qad QbxR QbxW QbxX QbAE QfI QbAX QGI QH4 QeK QD2 Qaa.
Import SourceSemantics.
Import QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem YhGi(start s mid en t:state 64 HostMemory.HostMemory)parent previous hp dst rv:mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydl start Yo0 s ->mapped s ->Yn s hp ->aligned 3 hp ->YcC s parent previous ->evaluate(Yo0,s)=(None,mid) -> (forall a,a<>(parent+n2w 96)%w ->memory en a=memory mid a) ->globals en=globals mid ->memaddrs en=memaddrs mid ->mapped en ->Ya en(strlit "dst")dst ->Yj en parent 136=panSem.Word dst ->evaluate(Yh guestFn_htab_union_into,en)=(Some(panSem.Return rv),t) ->YhEO t parent/\YhGV s t parent hp.
Proof.
intros M Fr Ev H Max At Ms Hs Al(tab&k&n&o&cap&size&stride&Sl&Ready&Order&Own&Gap&Above&_)Loop Store G D Me Dst Target Union.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Own as(l&data&count&c&Slot&Vec&Low&End&Pos&Fit&Room&Sep).
specialize(Above l Slot).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y7j s parent hp tab k n o cap size stride Hs Ready Order)as Band.
assert(Safe:forall a,YyM s tab parent a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|A]];try(rewrite Off by lia;right;lia);specialize(Band a A);lia. }
destruct(Yf7f start s mid parent hp(YyM s tab parent)M Fr Ev H Max Safe(or_introl eq_refl)At Own Loop)as(_&Keep).
assert(High:forall a,YyM s tab parent a ->memory en a=memory s a).
{ intros a Cell;rewrite Store;[exact(Keep a Cell)|].
intro E;subst a;destruct Cell as[Eq|[Eq|A]].
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- specialize(Band _ A);rewrite Off in Band by lia;change(w2n hp<=scratchStart)in Max;lia. }
assert(SlotE:Yj en parent 136=panSem.Word tab)by(rewrite<-Sl;apply High;right;now left).
rewrite SlotE in Target;injection Target as<-.
destruct(Yf65 Yo0 s mid hp None ltac:(vm_compute;reflexivity)Ms Hs Al Max Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(He:Yn en cursor)by(unfold Yn;rewrite G;exact Ptr).
assert(Re:YnC en tab k n o cap size stride).
{ refine(YWn s en tab k n o cap size stride Ready _ _ _).
- rewrite D;exact(proj1(evaluate_invariants _ _ _ _ Loop)).
- intros low(h&Ph&B);unfold Yn in Hs;rewrite Hs in Ph;injection Ph as<-.
exists cursor;split;[exact He|lia].
- intros;apply High;right;now right. }
destruct(YhGh en t parent tab k n o cap size stride cursor rv Me Fr Dst Re Order SlotE He Align(proj2 Span)Union)as(Origin&Upper).
split.
{ refine(YhEP t parent tab k n o cap size stride _(proj1(Yf5V en t tab k n o cap size stride rv Me Dst Re Union))).
unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact SlotE. }
split.
- intros base len Seg;destruct(Origin base len Seg)as[Prev|New];[left|right;lia].
refine(YC2 s en parent tab base len Sl _ _ Prev).
+apply High;right;now left.
+intros i I;apply High;right;right;left;rewrite Yo by(pose proof(w2n_lt parent);cbn in I;lia);cbn in I;lia.
- exists l;split;[exact Slot|split].
+unfold Yj;rewrite Upper by(rewrite Off by lia;lia);rewrite<-Slot;apply High;now left.
+intros top Pt.
destruct(Yf65(Yh guestFn_htab_union_into)en t cursor _ ltac:(vm_compute;reflexivity)Me He Align(proj2 Span)Union Logic.I)as(h&Ph&_&Grow).
unfold Yn in Ph,Pt;rewrite Pt in Ph;injection Ph as<-.
refine(YgCF s mid t l _ cursor top _(proj1 Grow)_).
*refine(YhGg start s mid parent hp l(fun a=>a=(parent+n2w 88)%w)M Fr Ev H Max _ eq_refl At _ Slot Loop cursor Ptr).
-- intros a ->;right;rewrite Off by lia;lia.
-- exists l,data,count,c;refine(conj Slot(conj Vec(conj Low(conj End(conj Pos(conj Fit(conj Room _))))))).
intros a Eq;apply Sep;now left.
*intros i I;unfold Yj;rewrite Upper by(rewrite Yo by(pose proof(w2n_lt parent);lia);lia).
apply Store;intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import Qlg QaD QbSn QbxR QbxY QaMf QZ QsH QT Qag Q8Z Qcl Ql8 Qao QfI Qam QaG QdM QQ Qac QaA QpS Qaf QJ Qbv Q4Y QlS QmX QN Qap QaT QiN Qae Qaz Qad QbwI.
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
Local Definition union_site:=match Yvg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhGj(start s t:S)parent previous hp rv:mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydl start YWi s ->Yn s hp ->aligned 3 hp ->YcC s parent previous ->evaluate(YWi,s)=(Some(panSem.Return rv),t) ->YhEO t parent/\YhGV s t parent hp.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfQK _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfQK _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfQK _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfQK _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yo0 Yvg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydl start(Seq Yo0 Yvg)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(YdE Yo0 Yvg _ _ _ ltac:(intros a b v E;exact(YfQ Yo0 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcY _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YpX in End;subst u4.
destruct(YaD YF union_site b)as(j&W).
destruct(YCQ _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydl start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf7Y start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply Qbv.loaded_word. }
assert(Fe:YcC entry parent previous).
{ refine(Yoi s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhGi start entry mid en fin parent previous hp dst val M Fr Ev Hp Hi ALoop Men H Al Fe Loop Cell Ge De(path_mapped _ _ _ _ M AUbody)D Target Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
unfold YhEO,YhGV,YeP,YgCD,Yj,Yn in Post|-*.
rewrite Mt,Gt;exact Post.
Qed.
End QbxZ.
Module Qbxa.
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
Import Qlg QbSn QbxR QbxZ QuH QZ QT QU Ql8 Qaa Qao QfI QbDo QQ Qwk Qac QaA Qbn QJ QaS Q4Y QeK QlS QY QN QBl Qap QbDp QPw QiN Qae Qba Qad QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhGk(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcC s parent prec ->evaluate(Ydl,s)=(None,t) ->YhEO t parent/\YhGV s t parent hp0.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbNa Ydl s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaD YF Ydl s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=Yawz s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,Yawz;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfQI en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycm en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfQA s u parent child YWi(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbJ _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YBX parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YBX parent(parent+n2w 136)%w/\YBX parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals u))by(intros low Lw;unfold YaK in*;rewrite G;exact Lw).
assert(KO:forall a,Yep s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfQF s parent prec hp0 a(Yfg _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(Yoi s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yn u hp0)by(unfold Yn;rewrite G;exact H0).
destruct(YhGj s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as(Extent&Del&l&Slot&End&V).
assert(Post:YhGV s last parent hp0).
{ destruct Pk as(tab&keys&nodes&ord&cap&size&stride&Sl&_& (_&_&_&_&Top) &_).
split.
- intros b len Seg;destruct(Del b len Seg)as[Old|New];[left|now right].
refine(YC2 s u parent tab b len Sl(Keep _(proj1 H136))_ Old).
intros j J;apply Keep,Num;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia).
cbn in J;intuition lia.
- unfold Yj in Slot;rewrite Keep in Slot by exact(proj2 H136).
exists l;split;[exact Slot|split;[exact End|]].
assert(K:forall i,List.In i[0;8;16] ->Yj u l i=Yj s l i).
{ intros i I;apply KO;right;exists l;split;[exact Slot|exists i;auto]. }
intros top H d c D C Small;specialize(V top H d c D C Small).
rewrite(K 0 ltac:(cbn;auto)),(K 16 ltac:(cbn;auto))in V;exact V. }
split;[unfold YhEO,YeP,Yj,Yn in Extent|-*;cbn[set_locals memory globals];rewrite Mz,Gz;exact Extent|].
unfold YhEO,YhGV,YeP,YgCD,Yj,Yn in Post|-*.
cbn[set_locals memory globals];rewrite Mz,Gz;exact Post.
Qed.
Theorem YhGl(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcC s parent prec ->evaluate(Ydl,s)=(None,t) ->YhGV s t parent hp0.
Proof.
intros M Fr Gap Ev Ch H Max Al Full Run.
exact(proj2(YhGk s t parent prec hp0 child M Fr Gap Ev Ch H Max Al Full Run)).
Qed.
End Qbxa.
Module Qbxb.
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
Import Qb3 Q95 QbbW QU Ql8 Qao QfI Qql QUA Qey QQ QXV QeK QN QbAD QbAE QbdP QblJ Qbxa QbxR Qnn QaQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGm(s t:S)bs tx msg fence first parent:Prop:=forall b len,YcK t parent b len ->24<=len ->YcK s parent b len \/ (w2n msg+176<=w2n b/\ exists owns,YZ t bs tx msg fence first owns/\owns b len).
Lemma YhGn(s u t:S)bs tx msg fence first parent:YhGm s u bs tx msg fence first parent ->Ycc u t bs tx msg fence first -> (forall b len,YcK t parent b len ->YcK u parent b len) ->YhGm s t bs tx msg fence first parent.
Proof.
intros R P B b len A Size.
destruct(R b len(B b len A)Size)as[Old|(Low&owns&Rt&O)];[now left|].
right;split;[exact Low|exists owns;exact(conj(P owns Rt)O)].
Qed.
Theorem YhGo(u t:S)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcC u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(Ydl,u)=(None,t) ->YhGm u t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf66 u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgVe u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Post:YgV t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ refine(YrP u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf62 u t None _ _(proj1 M)Run);cbn;auto. }
destruct(YhGk u t parent previous hp child M Fr Above(proj1(proj1 I))Ch Ptr Limit Al Pk Run)as(Extent&Del&l&Slot&End&Origin).
intros b len Alloc Size.
destruct Alloc as[Rel|(v&cap&V&Data&Cap&Small&Heap& ->)].
- destruct(Del b len Rel)as[Old|New];[left;now left|right].
exact(YgbB u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b len(proj1 L)Post New Size(proj2(Extent top P b len Rel))).
- rewrite End in V;injection V as<-.
destruct(Origin top P b cap Data Cap Small)as[(D0&C0)|(New&Fit&_)].
+left;right;exists l,cap;auto 8.
+right;exact(YgbB u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm b(8*cap) (proj1 L)Post New Size Fit).
Qed.
End Qbxb.
Module Qbxc.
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
Import Qb3 Qao QN QblJ Qbxa QbxR Qnn QaQ Qbxb QbxS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhGp(s t:S)parent(hp:word 64)bs tx msg fence first:Prop:=forall b len,YcK t parent b len ->YcK s parent b len \/ (w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\ exists owns,YZ t bs tx msg fence first owns/\owns b len)).
Lemma YhGq(s t:S)parent hp bs tx msg fence first:YhGX s t parent hp ->YhGm s t bs tx msg fence first parent ->YhGp s t parent hp bs tx msg fence first.
Proof.
intros O R b len A.
destruct(classic(YcK s parent b len))as[Old|New];[now left|right].
split;[destruct(O b len A);tauto|intro Size;destruct(R b len A Size);tauto].
Qed.
Lemma YhGr(s u t:S)parent hp bs tx msg fence first:YhGp s u parent hp bs tx msg fence first ->Ycc u t bs tx msg fence first ->forall b len,YcK u parent b len ->YcK s parent b len \/ (w2n hp<=w2n b/\ (24<=len ->w2n msg+176<=w2n b/\ exists owns,YZ t bs tx msg fence first owns/\owns b len)).
Proof.
intros O P b len A;destruct(O b len A)as[Old|(Low&R)];[now left|right].
split;[exact Low|intro Size].
destruct(R Size)as(H&owns&Rt&Own);split;[exact H|exists owns;exact(conj(P owns Rt)Own)].
Qed.
Lemma YhGs(s t:S)parent hp bs tx msg fence first:YhGp s t parent hp bs tx msg fence first ->YhGX s t parent hp.
Proof. intros O b len A;destruct(O b len A)as[Old|(Low&_)];auto. Qed.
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
Import Parameters.
Import SourceSemantics.
Import Qbgd Qa2 Qr6 Qye Qaa Qao Qcd Qbz QQ Qzs QJ Qps QnA QN QSd Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Let keys:=strlit "ev"::strlit "cur_cont"::Yy1.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGt(s t:S) (parent prev:word 64) (Gap:w2n prev+104<=w2n parent):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxJ s scratchStart(w2n prev) ->evaluate(Ys8,s)=(None,t) ->Ycc s t bs tx msg fence first.
Proof.
intros Fr M End Range Run owns Rt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yddk s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Yjg s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply K;now left.
Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGu(s t:S)parent r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yjx,s)=(r,t) ->Ycc s t bs tx msg fence first.
Proof.
intros M Fe Ev Run owns Rt.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Yjg s t _ _ _ _ _ _ Rt Dom Be _ _).
- intros k I;apply Keys;right;right;exact I.
- intros;apply HK;lia.
Qed.
End Dispatch.
End Qbxd.
Module Qbxe.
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
Import Qbx9 QbxV QbxS QbxP QbxQ QbxU QbxT QZ QA9 Qag QU QXn Qcl Qcw Qr6 Qye Qao Qcd Qbz QaG QKU QQ Quz QJ Qab QN QcE Qbxc Qb3 Qbxd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhGv(en s last origin:S)result parent prev child empty hp bs tx msg fence first:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcw.finish_body en Yef s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) ->return_view last parent prev -> (forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child -> ((Yj s child 160<>panSem.Word(n2w 0) /\p=Yke) \/ (Yj s child 160=panSem.Word(n2w 0) /\p=YAi)) ->reached Qcw.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent prev ->YhGp origin v parent hp bs tx msg fence first) ->YhGp origin last parent hp bs tx msg fence first.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch View Account.
assert(Split:exists t r,evaluate(Yjz,s)=(r,t) /\ ((r=None/\evaluate(Yjx,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yjz Yjx,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhFy Qcw.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
assert(Keep:forall q,YhGT parent prev q ->memory last q=memory v q).
{ intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
pose proof Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
refine(YhB Yjx t q(proj1 Mt)_(Yjx,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax7 as(Calls&Glob&Checked).
apply(YCR _ _ _ _ _ _(proj1 Mt)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhGT,YQz in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
}
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow(YhGa v last parent prev Keep View))as O.
destruct View as(z&l&Pz&Slot&Place&Post).
assert(B:YhGc v last parent).
{ refine(YhGf v last z parent prev l Fr Pz Slot(fun a W=>Post a(or_introl W))_).
intros a W;apply Keep;left;unfold YhGe in W;unfold YQz;lia. }
intros b len Alloc.
refine(YhGr origin v last parent hp bs tx msg fence first O _ b len(proj1 B b len Alloc)).
refine(Yfa v t last _ _ _ _ _(Ya3 v t _ _ _ _ _ Frame)_).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|intros owns Rt;exact Rt].
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhGu _ _ _ _ _ t last parent _(YI _ _ _ _ Run M)Fr Ev Release).
Qed.
End Qbxe.
Module Qbxf.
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
Import Qb4n QZ QA9 Qa2 QT8 Qao Qaki Qql QQ QUk Qi0 QSB QbEC QN Qbs Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhGw {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->exists hp top,table_heap_frame s t hp top/\ forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists hp,top;split.
2:{ intros k I;refine(YbP k _(YbL k 8)Ypv _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply YqX;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
End Qbxf.
