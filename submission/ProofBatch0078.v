From Candidate Require Import ProofBatch0021 ProofBatch0003 ProofBatch0054 ProofBatch0047 ProofBatch0040 ProofBatch0011 ProofBatch0006 ProofBatch0000 ProofBatch0071 ProofBatch0057 ProofBatch0055 ProofBatch0077 ProofBatch0019 ProofBatch0002 ProofBatch0035 ProofBatch0004 ProofBatch0009 ProofBatch0014 ProofBatch0007 ProofBatch0067 ProofBatch0013 ProofBatch0025 ProofBatch0024 ProofBatch0023 ProofBatch0036 ProofBatch0022 ProofBatch0074 ProofBatch0073 ProofBatch0075 ProofBatch0056 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0044 ProofBatch0005 ProofBatch0020 ProofBatch0028 ProofBatch0029 ProofBatch0060 ProofBatch0069 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0008 ProofBatch0001 ProofBatch0051 ProofBatch0072 ProofBatch0046 ProofBatch0053 ProofBatch0063 ProofBatch0034 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0042 ProofBatch0049 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0061 ProofBatch0065 ProofBatch0070 ProofBatch0045 ProofBatch0041 ProofBatch0062 ProofBatch0064 ProofBatch0066 ProofBatch0076.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qb55.
Import Qa4 Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QhP Qat Qau Qae QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcU QNc Qb54 QnT QaE Qx2 QJw Qsd Qm5 QqV Qab Qpl.
  Definition YesB {F}(x:state 64 F)log b len(extra:word 64->Prop):=exists hp items count,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals x)journal_key=Some(ValWord count) /\ Ydn x hp(fun c k=>(c=b/\k=len) \/ (c=log/\k=YP))items/\ List.NoDup(map Yo items) /\ (forall i tab,w2n i<w2n count ->Yl x(YhU log i)0=Word tab ->List.In tab(map Yo items)) /\ (forall t,extra t ->List.In t(map Yo items)).
Definition YesC {F}(x:state 64 F)log b len:=YesB x log b len(fun _=>False).
Lemma YesD {F}(x y:state 64 F)hp owns items:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->Ydn x hp owns items ->Ydn y hp owns items.
Proof.
intros Mem Dom Byte(Rows&Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma YesE {F}(x y:state 64 F)log b len extra:Yj y=Yj x ->YesB x log b len extra ->YesB y log b len extra.
Proof.
intros Same(h&items&count&P&A&L&N&Gr&ND&C&Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yn;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(YesD x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yl;rewrite Mem;exact C|exact Covered].
Qed.
Lemma YesF {F}(s t:state 64 F)hp owns items tab key rv r:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ydn s hp owns items ->List.NoDup(map Yo items) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->List.In tab(map Yo items) ->Yo r=tab ->YaT s hp r ->Y1C hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/ (exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->exists stop items',Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ Ydn t stop owns items' /\map Yo items'=map Yo items/\ (forall b n a,owns b n ->YD b n a ->memory t a=memory s a) /\ FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q&Eq&I).
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre&post& ->);rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
pose proof(Ywu s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yd3i s t hp owns pre r post Gr ND D B Writes(proj1(Yd4j s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G&W).
exists hp,(pre++r::post).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yo r<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo post)(Yo r)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(r::pre++post) (fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(Yes9 s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YeJg hp r key J)H Al Lim M T K V SetRun)as(top&arrays&P&At&Span&Origin&Ready&Members&Keep).
exists top,(pre++Yd7 r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+exact(YDc t top owns _ _(fun a=>proj1(middle_members pre post(Yd7 r arrays)a))Members).
+rewrite !map_app;reflexivity.
+intros b n a O A;exact(Keep b n a(or_introl O)A).
+exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.
Import Qaa.
Lemma YesG {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:YesB w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbQ ->w2n(count-n2w 1)%w<w2n count ->Yl w(YhU log(count-n2w 1)%w)0=Word tab ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->Yn en hp ->Yo r=tab ->YaT en hp r ->Y1C hp r key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YesB fin log b len extra/\forall a,YD b len a ->memory fin a=memory w a.
Proof.
intros(h&items&c&P&Al&Lim&N&Gr&ND&C&Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as<-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yn in E,H;rewrite H in E;injection E as<-.
assert(Ge:=YesD w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(YesF en fin hp _ items tab key rv r M H Al Lim Ge ND ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]]) (C _ _ Lt Tab)Addr Row J T K Run)as(top&items' &Ptr&A&Max&G&Eq&W&Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+now rewrite Eq.
+split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B&U).
unfold Yl in*;rewrite(W log YP _(or_intror(conj eq_refl eq_refl)))in Slot.
*now rewrite Mem in Slot.
*unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.
Definition YLa {F}(x y:state 64 F)log:=forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yn x hp ->w2n b+len<=w2n hp) ->YesB x log b len extra ->YesB y log b len extra/\forall a,YD b len a ->memory y a=memory x a.
Lemma pass_frame {F}(x y:state 64 F)log:Yj y=Yj x ->YLa x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(YesE x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.
Lemma YesH {F}(x y z:state 64 F)log:Yj z=Yj y ->YLa x y log ->YLa x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr&W).
split;[exact(YesE y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qb55.
Module Qb56.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG QaF FrameIterationWork Qap QQ Qby Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase Qao Qay QgH QaF.
Import Ast.
Import QN QT Qh6.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnT Qas Qa4 QeG.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Definition YVs(op:word 64):bool:=match Ygr op dispatcher with|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys|_=>false end.
Lemma YVB {F}(s t:state 64 F)op:mapped s ->eval s Yar=Some(ValWord op) ->YVs op=true ->evaluate(Yz,s)=(None,t) ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YVs in Check;destruct(Ygr op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(Yl2 _ _ _ R(Ya2 s op)eq_refl)as(_&Same&_);rewrite Same in Exec.
exact(YbU key _(YbM key 8)p(proj1(forallb_forall _ _)Check key In) (Ya2 s op)z r(proj1 M)Exec). }
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Keep z _ Run).
- pose proof(YI _(Ya2 s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
change(FLOOKUP(globals(Yj t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbU key _(YbM key 6)YnY ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.
Lemma YesI b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YVs(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YVs(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qb56.
Module Qb57.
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
Import alignment.
Import Ast.
Import Parameters.
Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT Qbe Qf0 Qae QaQ QZ7 Qat Qa9 QJ Qab QgM Qjy QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl Qbi QaBh QaT Qef Qnj Qha QgV Qkb QiP QmZ QaX.
Import ProtectedGlobal.
Import QbX QaM QaH QfF Qqb QtK QeN QaYI Qa0 Qbm QfS Qb5 QbO Qnr Qasc Qwt Qlc Qow Qdc QbY Qg2 Q53 QtU Qa0Z QZH Qa0x QhA QhI Qc2 QeQ QaP QpE Qaa1 QiZ QaYF Quj QPP QQh Q8G Qcs QaoR Qas.
Import FrameIterationWork Qa3.
Import QdO Qmu QCf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YesJ {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr region tx)tx)(old++fresh) ->exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\Yaw r=60/\w2n arr+128<=w2n(Yo r) /\ YaB s hp r/\Yau(YPu bs tx(old++fresh))r/\Yau(fun b len=>b=buf/\len=64)r/\ YvK segments records zones r.
Lemma YesK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yj t=Yj s ->YesJ s bs pl rows n bo arr tx log builder buf segments records zones ->YesJ t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(YesJ(Yj t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qb57.
Module Qb58.
Import Qas.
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
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qag QbY Qab Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO Qcx QauW QcC Qb5.
Import Qb57 QlC.
  Theorem YesL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->YesJ s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YesJ t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ YaB s hp r/\YaB t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&B&Y&ND&Gr&Bounds).
destruct(Index hp old fresh H B Y Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yn s h ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yn in P;rewrite H in P;injection P as<-.
destruct Ready as(L&_&Wide&Content);exact(Yh1 s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])xs ->List.Forall2(YaU s tx)tx_rows ys ->Yeq s h owns(xs++ys) ->forall item,List.In item(xs++ys) ->Yau extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(Yrs s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YU in*;tauto. }
assert(Orig:Ya6 s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaU s bs)(block_rows++[YaL])xs ->List.Forall2(YaU s tx)tx_rows ys ->Yeq s h owns(xs++ys) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(xs++ys) /\Yo q<>tab/\YV q b len) /\YD b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b&len&R&W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(YeA8 s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top&os&fs&P&Align&Hi&Bo&Tf&Full&Grow&Keep&_).
assert(SameName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(exact(Yao _ _(proj1 storage_allocation_keeps_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:YaB t top r).
{ pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Ygu s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yn in P';rewrite P in P';injection P' as<-.
destruct(Yrs t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+exact ReadyAtExit.
+split;[|split;[exact Scratch|]].
*intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YU;auto.
*intros b len Piece;destruct(SeparatedRanges b len Piece)as((p&size&Owned&L&U) &Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qb58.
Module Qb59.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat QbV Qa9 Qau Qae Qa0 Qdq QaT Qbm Qcx QJ Qab QT QpZ QQ8.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qas8 ProtectedGlobal QM4 QaQ.
Import Qaue Qio Qaz Qbe Qkv Qab Qaur Qb57.
  Theorem YesM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YE bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya6 s bs pl rows n bo arr tx log builder ->YesJ s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->YesJ t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&Catalog).
pose proof(Qio.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Globals,H in Ph;injection Ph as<-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q&b&len&R&Seg&Cell)]];apply Around.
- unfold YD in Bound;lia.
- unfold YD in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YU,buf in*;unfold YD in Cell;lia. }
destruct(YeBe s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Ydw s hp r b len Ready Seg);unfold YD in Cell;right;lia.
Qed.
End Qb59.
Module Qb5A.
Import Qas.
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
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qag QbY Qab Qbi Qat QfS QbV Qa0 QdY Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qcx Qdq QhW Qc7.
Import alignment.
Import QcC Qb5 Qb57.
Example witness_preserves_storage_index:forallb(Qag.entry_ok(Yag true)Yr6)(functions guestAst)=true/\keeps_key(Yag true)Yr6 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YesN {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->YesJ en bs pl rows n bo arr tx log builder buf segments records zones ->YesJ last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaU last bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yeq last next owns(old++fresh)).
{ apply(YyO en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yn in P;rewrite H in P;injection P as<-.
destruct(Yrs last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydw en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qb5A.
Module Qb5B.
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
Import alignment.
Import Ast.
Import Parameters.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QQ QaQ Qad QiF Qef Qae QJ Qbb QdC Qnj QG Qha QgV QY Qn1 Qkl Qkb Qab QiP QmI Qok Qpi Qpj QoC Qau Qek Qp4 Qkk QZ4 QZI Q43 Qnl Qde QaYI QaT QeZ Qa0 Qcq Qbm QaYK Qag QfS Qfi QM4 Qat Qa9 Qb5 Qpl Qauo Qbe Qf0 Qac QzS Qaum Qaun QatW QaM Qasc.
Import Qfu ProtectedGlobal.
Import Qap Qa7 QgM Qwt Qlc Qow Qdc QbY QmZ Qr7 Quw Qg2 Q53 QtU Qa0Z QZH Qa0x QVb QaX QzI QaBh QbX QeO QhA QkI Qc7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
  Import QlC.
Definition YesO {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=exists hp ix,Yn s hp/\aligned 3 hp/\w2n h0<=w2n hp<=w2n Yy/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\Yaw ix=60/\YaB s hp ix/\Yau(YuR owns buf)ix/\Yo ix=Yo ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma YesP {F} ref h0 buf owns(s t:state 64 F):Yj t=Yj s ->YesO ref h0 buf owns s ->YesO ref h0 buf owns t.
Proof.
intros E(hp&ix&H&A&Rg&G&W&R&Sep&Addr&Orig).
exists hp,ix;split;[change(Yn(Yj t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)));now rewrite E|split;[exact W|split;[change(YaB(Yj t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma YesQ:forall s t rv,reached root start(YhT true)s ->Ya s(strlit "kb")buf ->YesO ref h0 buf owns s ->evaluate(YhT true,s)=(Some(panSem.Return rv),t) ->YesO ref h0 buf owns t/\Ycf owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp&r&H&A& (Lo&Max) &Name&Width&Ready&Apart&Addr&Prior).
destruct(YeBr true s t rv C Run)as(en&z&ret&Site&SetRun&End).
destruct(Ye0n true s en C Site)as(tab&key&val&Table&T&Kk&V).
rewrite(proj2(Yaf _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as<-.
pose proof(YeBv true s en buf C K Site)as Arg.
destruct(Yqf YbkB(YhT true)s en setter(w2n hp)setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Ptr&Grow&Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YeMN initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)as(h' &P&_&_&Al).
rewrite Ptr in P;injection P as<-.
assert(Live:YaB en h r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbH _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(Yh1 s hp _ _ _ _ Content L Wide b len Seg)as(_&_&B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Ye8G true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YD in Cell;unfold YU in Ap2;lia. }
assert(Bounds:forall b len,YuR owns buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YeBw en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)as(top&arrays&Hp&Ag&Span&New&Away2&Rel&Words).
assert(Glob:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true)).
{ exact(Yao _ _(proj1 storage_allocation_keeps_index)(YhT true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(Yd7 r arrays);split;[change(Yn(Yj t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(YaB(Yj t)top(Yd7 r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yj t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Ye8G true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YD in Cell;unfold YU in Ap2;lia.
Qed.
End Alloc.
End Qb5B.
Module Qb5C.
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
Import alignment.
Import Ast.
Import Parameters.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QaQ Qad QiF Qef QJ Qnj Qha QgV QdQ QeE Qkl Qkb Qab Qox QiP QmI Qok Qpi Qpj QoC Qau Qek QaL Qp4 Qkk QZ4 QZI Q43 Qnl Qde QaYI QaT QeZ Qa0 Qcq Qbm QaYK QfS Qfi QM4 Qat Qa9 Qb5 Qpl Qbe Qf0 QaZ Qaum Qaun QatW QaM Qasc.
Import Qfu ProtectedGlobal.
Import Qap Qa7 QgM Qwt Qlc Qow Qdc QbY QmZ Qr7 Qg2 Q53 QtU Qa0Z QZH Qa0x QVb QaX QzI QaBh QbX QeO QhA QkI Qc7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QlC Qb5B Qa9 QdQ.
  Definition YesR(ai si:table_instance):=Yau(YV ai)si/\Yau(YV si)ai.
Lemma YesS {F}(s:state 64 F)hp r:YaB s hp r ->forall c k,YV r c k ->w2n c+k<=w2n hp.
Proof. intros(B&_&Wide&C)c k S;destruct(Yh1 s hp _ _ _ _ C B Wide c k S)as(_&_&Hi);exact Hi. Qed.
  Lemma YesT {F}(s:state 64 F)hp r:YaB s hp r ->forall c k,YV r c k -> (c=Yo r/\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_&_&_&C);destruct C as(_&_&_&_&_&Shape).
assert(Lay:exists pos cap',YdN s(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yaw r)(table_stride r)cap' /\cap'=Yde(table_arrays_at r)).
{ destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos&cap' & ((Hd&NE&OE) &K88&KN&_) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.
  Import Qde QeE QaL.
Lemma YesU {F}(s:state 64 F)tab off v v':Yan s tab off v ->Yan s tab off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma YesV(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.
  Lemma YesW {F}(s:state 64 F)stop tab size stride segs hp r:YBI s stop tab size stride segs ->YaB s hp r ->Yo r=tab ->forall c k,YV r c k ->w2n tab<=w2n c/\w2n c+k<=w2n stop.
Proof.
intros(ks&ns&ord&half&L&Hd&_&_&_&_&_&End&_)(B&W&Wide&C)Addr.
destruct C as(_&_&_&_&EndR&Shape).
assert(LH:exists pos next,YdN s(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))pos(Yaw r)(table_stride r)(Yde(table_arrays_at r)) /\ Ydd s(Yo r)(n2w 0)next(Yde(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay&Hr&_)|(pos&next& ((Lay&Hr) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos&next&Lr&Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88&NO&OL) &K88&KN&_&_&_&S8&S32&S40&_&S48).
pose proof Lr as((H88' &NO' &OL') &K88' &KN' &_&_&_&S8' &S32' &S40' &_&S48').
pose proof(YesU s tab 32 _ _ S32 S32')as Ek.
pose proof(YesU s tab 40 _ _ S40 S40')as En.
pose proof(YesU s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_&C80).
destruct(Hr 80(n2w(Yde(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_&C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yy);pose proof(w2n_lt stop).
assert(Ec:2*half=Yde(table_arrays_at r)).
{ change((2*half)mod dimword 64=Yde(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(YesU s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply YesV;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.
Import QfS Qb5.
Example YesX:Yag false=strlit "bal_idx_accts" /\Yag true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YesY {F}(s:state 64 F)lo buf ai si ha hs:initialized_builder_tables s lo buf builder_rows ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo si)) ->YaB s hs si ->YesR ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct YesX as(Na&Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1&_&_&_&stop2&G2&_&E2&stop3&G3&_&E3&_).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(YesW s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(YesW s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_&HiA);destruct(SpS c k Sc)as(LoS&_);unfold YU;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS&_);destruct(SpA c k Sc)as(_&HiA);unfold YU;lia.
Qed.
End Qb5C.
Module Qb5D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qa0 Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qb5.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWr QatU QatW Qpl QatX Qaum Qaun Qfi Qlc Qkl Qaup Qaue QdO QEf QTm Qkv QlC Qb5C QfS Qb5.
  Definition builder_indices_apart {F}(s:state 64 F):=forall ai si ha hs,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo si)) ->YaB s hs si ->YesR ai si.
Lemma YesZ {F}(s:state 64 F)lo buf:initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(YesY s lo buf ai si ha hs Init). Qed.
      End Qb5D.
Module Qb5E.
Import Qas.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn QhI QbY Qab Qaz Qbi Qat QfS Qfi QbV Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO Qcx Qdq QcC QatX Qb5.
Import Qkv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat QbV Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QaT Qbm Qcx QZ QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qas8 ProtectedGlobal QM4 QaQ.
Import Qaue Qb5 Qkv Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat QbV Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QaT Qbm Qcx QZ QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Import alignment.
Import Qas8 ProtectedGlobal QM4 QaQ.
Import Qaue Qb5 Qaz Qbe Qkv Qab.
Import Qas.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn QhI QbY Qab Qaz Qbi Qat QfS Qfi QbV Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO Qcx Qdq Qaz.
Import alignment.
Import QdO QcC Qkv QWe Qaus.
Import Qas.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qdn QhI QbY Qab Qaz Qbi Qat QfS Qfi QbV Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO Qcx Qdq Qc7.
Import alignment.
Import Qb5 Qnr.
Import Qb57 Qkv Qaur Qaus Qw5 Qb58 Qb59 Qb5A.
Import Qb5D QayS QcF QcC QbV QWe Qbe.
  Definition Yesa {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YesJ s bs pl rows n bo arr tx log builder buf segments records zones/\ builder_indices_apart s.
  Lemma Yesb {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Ya6 s bs pl rows n bo arr tx log builder ->Yesa s bs pl rows n bo arr tx log builder buf segments records zones ->exists hp ai si,Yn s hp/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ai)) /\YaB s hp ai/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo si)) /\YaB s hp si/\ (forall b len,YV ai b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ (forall b len,YV si b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) /\ Yau(fun b len=>b=buf/\len=64)ai/\Yau(fun b len=>b=buf/\len=64)si/\ w2n arr+128<=w2n(Yo ai) /\w2n arr+128<=w2n(Yo si).
Proof.
intros(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds)(Ia&Is&_).
destruct(Ia hp old fresh H B T Gr)as(ai&Na&Wa&Oa&Ra&Pa&Ka&_).
destruct(Is hp old fresh H B T Gr)as(si&Ns&Ws&Os&Rs&Ps&Ks&_).
assert(Span:forall r,YaB s hp r ->Yau(YPu bs tx(old++fresh))r ->forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Ydw s hp r b len R Seg)as(L&E).
pose proof R as(Lo&_).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YU in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.
  Lemma Yesc {F}(s t:state 64 F)ai si ha hs ha' hs':builder_indices_apart s ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ai)) ->YaB s ha ai ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo si)) ->YaB s hs si ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaB t ha' ai ->YaB t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yo ai'=Yo ai)by congruence.
assert(Es:Yo si'=Yo si)by congruence.
rewrite(Yba t ha2 ha' ai' ai(YaQ _ _ _ Ra2)(YaQ _ _ _ Ra')Ea).
rewrite(Yba t hs2 hs' si' si(YaQ _ _ _ Rs2)(YaQ _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
Lemma Yesd {F}(s t:state 64 F):Yj t=Yj s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo ai)))in Ga.
change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo si)))in Gs.
change(YaB(Yj t)ha ai)in Ra;change(YaB(Yj t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.
  Lemma Yese {F}(s t:state 64 F)hp r:YaB s hp r ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YaB t hp r.
Proof. intros R D B K;exact(YeMT s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma Yesf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:Yj t=Yj s ->Yesa s bs pl rows n bo arr tx log builder buf segments records zones ->Yesa t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia&Is&Ap);split;[exact(YeC2 s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(YesK s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(Yesd s t E Ap)].
Qed.
Theorem Yesg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:let buf:=YE bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Ya6 s bs pl rows n bo arr tx log builder ->Yesa s bs pl rows n bo arr tx log builder keybuf segments records zones ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Yesa t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia&Is&Ap)Globals D Byte Around.
split;[exact(YeC1 s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(YesM s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(Yesb s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))as(hp&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_&_&Oa&Os).
assert(K:forall r,w2n arr+128<=w2n(Yo r) ->YaB s hp r ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Ydw s hp r b len R Seg);unfold YD in Cell;right;unfold buf0 in*;lia. }
exact(Yesc s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals) (Yese s t hp ai Ra D Byte(K ai Oa Ra))(Yese s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yesh {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true) ->Yesa en bs pl rows n bo arr tx log builder buf segments records zones ->Yesa last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia&Is&Ap).
split;[exact(YeDM en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(YesN en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(Yesb en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))as(h&ai&si&H&Ga&Ra&Gs&Rs&Sa&Ss&_).
unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
assert(K:forall r,(forall b len,YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hp) ->forall b len a,YV r b len ->YD b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YD in Cell;lia. }
exact(Yesc en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks(Yese en last hp ai Ra D B(K ai Sa))(Yese en last hp si Rs D B(K si Ss))).
Qed.
Theorem Yesi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->Yesa s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yesa t bs pl rows n bo arr tx log builder buf next records zones/\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\ FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) /\ YaB s hp r/\YaB t top r) /\ (exists hp top r,Yn s hp/\Yn t top/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ YaB s hp r/\YaB t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia&Is&Ap)Ext Run.
destruct(YeC4 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)as(A& (h1&t1&ai&H1&T1&Ga&Ka&Ra&Ra')).
destruct(YesL s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)as(S& (h2&t2&si&H2&T2&Gs&Ks&Rs&Rs')).
split;[split;[exact A|split;[exact S|exact(Yesc s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem Yesj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->Yesa s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yesa t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@Yesi F);try eassumption.
Qed.
Theorem Yesk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) ->Yesa s bs pl rows n bo arr tx log builder buf segments records zones -> (forall b len,segments b len ->next b len) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yesa t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(Yesj s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W].
Qed.
End Qb5E.
Module Qb5F.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QlO QeB QdO Qat Qau Qa9 Qb5 QcF QcC.
Open Scope N_scope.
Import QoW.
  Definition Yesl {F}(s:state 64 F)hp directory segments records zones ceiling:=Y9y s hp directory segments records zones ceiling/\ (forall item,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo item)) ->YaB s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).
Lemma Yesm {F}(s:state 64 F)hp directory segments records zones ceiling:YcW s hp directory segments records zones ->w2n hp<=ceiling ->Yesl s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(YeDm s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(Yh1 _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma Yesn {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:YcW s hp directory segments records zones ->Yesl s hp directory segments records zones ceiling -> (forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo sindex)) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaB s hp sindex ->YaB t top sindex ->Yesl t top directory more records zones ceiling.
Proof.
intros Dir(Reads&SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(YeDn s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yo item=Yo sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Yba t top top item sindex(YaQ t top item Ready)(YaQ t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qb5F.
Module Qb5G.
Import Qas.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx Qio Qaz.
Import alignment.
Import QdO Qb5E.
  Theorem Yeso {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Yesa s bs pl rows n bo arr tx log builder keybuf segments records zones -> (forall b len,segments b len ->next b len) ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Yesa t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcI addr(record_key_size row)a ->exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\YD b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yesa en bs pl rows n bo arr tx log builder keybuf segments records zones)by(exact(Yesf s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yesf fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(Yesk en fin bs pl rows n bo arr tx log builder false row(Yo item)addr(n2w 1)rv keybuf segments next records zones Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
End Qb5G.
Module Qb5H.
Import Qas Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx QhX QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import QGw Qb5A Qb5E.
  Theorem Yesp input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->Yesa en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yesa last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(Yesh en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- exact(Yao _ _(proj1 witness_preserves_storage_index)(after_block_read,en)C(proj2 witness_preserves_storage_index)_ _ Run).
Qed.
End Qb5H.
Module Qb5I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr Qef QED QTG QeN Qas QYj QBZ QXB QYk.
Import alignment.
Import QXQ QYr QTm QYs QWe Qaz Ql7 QdO Qgq QeH Qkv Qab.
Import Qe2 Qb5E.
  Definition YYg {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yesa s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell.
Lemma Yesq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->YYg t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Frame Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(Yesf s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qb5I.
Module Qb5J.
Import Base Classical.
Import words.
Import panSem.
Import Qe2 Qgq QeH QdO Qas Qae Qab Ql7.
Open Scope N_scope.
Import Qb5E Qb5F Qb5I.
  Definition Ypw {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yesa s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\ Yesl s hp directory segments records zones ceiling.
Lemma Yesr {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YYg s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma Yess {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:YYg s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->w2n hp<=ceiling ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions(Yesm s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma Yest {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Yj t=Yj s ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Same Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(Yesf s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Yesl(Yj t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qb5J.
Module Qb5K.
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
Import QZ QU QhI QbY Qab Qaz Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qas Qc2 QbO Qcx QdO QCf Qauk Qe2 QeH QcC Qaz.
Import Qb5E Qb5F Qb5I Qb5J.
  Theorem Yesu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeBo s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(Yrs s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(Yesi s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' & (h&dest&index&OldHp&NewHp&Name&Same&Old&New) & (h2&dest2&sindex&OldHp2&NewHp2&SName&SSame&SOld&SNew)).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
unfold Yn in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as<-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeA1 hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeDk hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yesn s t hp top directory parts more records zones ceiling index sindex Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New SName SSame SOld SNew).
Qed.
Theorem Yesv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YYg t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(Yess s h bs pl rows n bo arr tx log buf cell directory floor(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(Yesu s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(Yesr t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem Yesw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YYg t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->Yeq s h owns(os++fs) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yo q<>tab/\YV q b len) /\YD b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(Yesv s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End Qb5K.
Module Qb5L.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa0 Qa9.
Import alignment.
Import Qcx Qa0.
Open Scope N_scope.
  Lemma Yesx {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:Ya6 s bs pl rows n bo arr tx log builder ->List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->Yl s tx w=Word a ->Yl s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&_&Tx&Unique&_)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_&G1) &_);destruct R2 as((_&G2) &_);destruct R3 as((_&G3) &_);destruct R4 as((_&G4) &_);destruct R5 as((_&G5) &_);destruct R6 as((_&G6) &_);destruct R7 as((_&G7) &_);destruct R8 as((_&G8) &_).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_=>apply List.NoDup_cons_iff in H as[? H]end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];match goal with Ha:Yl s tx ?w=Word a,Hb:Yl s tx ?j=Word a|- _=>repeat match goal with G:Yl s tx w=Word(Yo ?y) |- _=>rewrite G in Ha;injection Ha as Ha;clear G end;repeat match goal with G:Yl s tx j=Word(Yo ?y) |- _=>rewrite G in Hb;injection Hb as Hb;clear G end end;subst a;cbn[List.In]in*;intuition congruence.
Qed.
End Qb5L.
Module Qb5M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC Qcx Qa0 Qbm QaT QbO Qas Qaz Qab QaA QQ QN QT QJ QZ Qat QbE Qc2 QaL QU QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJR Qb5I Qb5K.
  Import Qazq Qb5L Qau Qcx.
  Definition journal_header {F}(s:state 64 F)(tx a:word 64):=exists j tab,List.In j[16;32;48;64;24;56] /\Yl s tx j=Word tab/\YD tab 88 a.
Definition Yesy {F}(bs tx:word 64)(x y:state 64 F):=forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/YD tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma Yesz {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny&Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows/\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; [exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)]; (split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma Yet0 {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:Ya6 s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yl s bs 72=Word a ->Yl s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ij Ga Gb Eq;subst b.
destruct(Ybv s bs _ old YaL Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybv s tx tx_rows fresh r Tx Ir)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yl s bs 72=Word(Yo q))in Gq.
change(Yl s tx(record_offset r)=Word(Yo q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(Yesz _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yet1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YYg t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaL else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaL]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yo r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybv s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybv s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YGo kind)=Some(ValWord(Yo r))).
{ destruct block;cbn[kind base row]in*.
- exact(YEi s "bs" bs 72(Yo r)Bs Slot).
- exact(YEi s "ts" tx 8(Yo r)Ts Slot). }
change(evaluate(YGm kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YGo kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(Yesq s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yl en base(record_offset row)=Word(Yo r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a In;rewrite Width in In.
refine(Yzg bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yo r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yea8 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Peer&Keep).
split;[exact Tables|split].
- apply(Yesq last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(Yesw en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j&tab&Ij&Gj&Cj).
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+exact(Yet0 s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+exact(Yesx s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity)Ij De Gj eq_refl).
Qed.
Theorem Yet2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YYg t bs pl rows n bo arr tx log buf cell directory floor/\ Yesy bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(Yet1 s t bs pl rows n bo arr tx log buf cell directory floor block addr M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep&Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low&Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;unfold YbE;right;right;right;right;right;split;reflexivity.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qb5M.
Module Qb5N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC Qcx Qa0 QaT QbO Qas Qab QN QT QJ QZ Qat QbE Qc2 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb5M Qa9 Qat Qae.
  Lemma Yet3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:Ya6 s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yl s tx j=Word tab ->exists hp,Yn s hp/\88<=w2n tab/\w2n tab+88<=w2n hp/\ forall b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YU b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp&old&fresh&H&_&_&_&_&_&_&_&Tx&_&Gr&_).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybv s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset r)=Word(Yo q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YV q(Yo q)88)by(left;split;reflexivity).
destruct(Yh1 s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End Qb5N.
Module Qb5O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC Qa0 QaT Qas Qab QN QT QJ QZ Qat QbE Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb5M Qa9 Qat Qdw QaD Qap Qaa QNQ Qa0.
Import Parameters.
  Lemma Yet4 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->journal_header s tx a ->w2n a+8<=scratchStart/\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp&old&fresh&warm&H&_&Lim&_&TF&FM&MF&FH&_&Ts&_&Tx&_&Group&_&Bounds)(j&tb&Ij&Gj&Ca).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybv s tx tx_rows fresh r Tx Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset r)=Word(Yo q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base&Width&Str&Rep) &Apart).
assert(Seg:YV q(Yo q)88)by(left;split;reflexivity).
destruct(Yh1 s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo&_&Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold YU in Sep.
pose proof YeTk;rewrite<-Tq in*;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite Yq in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yet5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->journal_header s tx a ->YH child ->forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo&Hi&_)off Off Eq.
destruct(Yet4 s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc&_).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb5O.
Module Qb5P.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcx Qas Qld QeB Qauq QiL QiI Qc2 QbO Qat Qau Qa9 QdO Qb5 QQ QG QT QJ Qac Qae Qad Qe7.
Open Scope N_scope.
Import QxE Qb5E Qb5F Qb5I Qb5J.
  Theorem Yet6 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdP(YbE bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Yon s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(Yd3c s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(YqC s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBz s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y7t _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(Yesh s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
destruct(proj1(proj2 Ix)hp os fs OldHp Block Tx Full)as(sindex&SGlobal&_&_&SReady&_).
refine(Yesn s t hp top directory parts parts records zones ceiling index sindex Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes sindex)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia. }
Qed.
Theorem Yet7 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ YYg t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(Yess s hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(Yet6 s t hp top bs pl rows n bo arr tx log buf cell directory floor(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(Yesr t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import Qu2 QavV QIp Qab Qan Qag Qby.
Example empty_storage_global:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Yg7)[Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yet8 {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->Ya6 s bs pl rows n bo arr tx log builder ->YYg s bs pl rows n bo arr tx log buf cell directory floor ->w2n YG<=w2n bs ->evaluate(Yg7,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YYg t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
assert(NamesS:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]++[Yag true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK&Key).
exact(Yao _ _ OK(Yg7,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(Yet7 s t hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)NamesS).
Qed.
End Qb5P.
Module Qb5Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QFD Qb5I.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yj t=Yj s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya6(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yesq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
End ActiveAccountLookup.
End Qb5Q.
Module Qb5R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD Qby QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLA Qb5I Qb5Q.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
End ActiveAccountLookup.
End Qb5R.
Module Qb5S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QFD QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qr5 Qb5I Qb5Q Qb5R.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
End ExternalCode.
End Qb5S.
Module Qb5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbi Qat QbV Qa9 QaT.
Open Scope N_scope.
Import Parameters.
Import Qas QfS Qb5 Qeg.
Theorem Yet9 {F}(s:state 64 F)lo buf hp:sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->exists account storage(cut:word 64),FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo account)) /\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo storage)) /\ Yaw account=28/\Yaw storage=60/\YaB s hp account/\YaB s hp storage/\ (forall b n,YV account b n ->w2n lo<=w2n b/\w2n b+n<=w2n cut) /\ (forall b n,YV storage b n ->w2n cut<=w2n b/\w2n b+n<=w2n buf).
Proof.
intros Low Fit(acct&_&A&_&stor&NameA&B&Ea&stop&NameS&C&Es&End).
change(w2n stop<=w2n buf)in End.
destruct(YcmB s acct stor(Build_record_table 0 28 32 32)ltac:(lia)ltac:(split;[change(YlI 28);unfold YlI;tauto|split;[vm_compute;discriminate|reflexivity]])Ea)as(ra&AddrA&SizeA&_&ReadyA).
destruct(YcmB s stor stop(Build_record_table 0 60 64 32)ltac:(lia)ltac:(split;[change(YlI 60);unfold YlI;tauto|split;[vm_compute;discriminate|reflexivity]])Es)as(rs&AddrS&SizeS&_&ReadyS).
assert(Lift:forall r h,YaB s h r ->w2n h<=w2n hp ->YaB s hp r).
{ intros r h(Base&Width&Wide&Content)Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s s h hp _ _ _(table_lanes r)_ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(Ydw s stor ra b n ReadyA Seg)as(L&H);rewrite AddrA in L;lia.
- destruct(Ydw s stop rs b n ReadyS Seg)as(L&H);rewrite AddrS in L;lia.
Qed.
End Qb5T.
Module Qb5U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qau Qae QbO Qa0 Qbi Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qb5.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qnr QWr QatU QatW Qpl Qau QatX Qaum Qaun Qfi Qlc Qkl Qaup Qaue QdO QEf QTm Qkv QlC Qb5C QcC Qb5.
Import Qb5D QbO QfS Qb5T Qas.
  Theorem YetA {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->initialized_builder_tables s builder buf builder_rows ->Yeq s hp(YbE bs pl rows n log bo arr(BuilderArena builder)hp)members ->exists r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\ Yaw r=60/\w2n builder<=w2n(Yo r) /\YaB s hp r/\Yau(YPu bs hp members)r/\ Yau(fun b len=>b=buf/\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(Yet9 s builder buf hp ltac:(unfold sourceBase in*;lia)Fit Tables)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_&_&_&C).
destruct(Yh1 s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(Yo st)88)as(_&_&_).
- left;split;reflexivity.
- destruct(Ss(Yo st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,YV st b len ->w2n builder<=w2n b/\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(Yo ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:YbE bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))by(unfold YbE;cbn[YqB builder_base];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(Yo st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L&H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer&In&PeerSeg)]].
+left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+right;lia.
+destruct(proj1 Group peer In)as(_&Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YU in*;lia.
- intros b len c k(-> & ->)Seg;right;specialize(Floor c k Seg);lia.
Qed.
  Definition YetB {F}(s:state 64 F)bs(arr:word 64):=exists hp buf r,Yn s hp/\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) /\Yaw r=60/\w2n arr+128<=w2n(Yo r) /\ YaB s hp r/\Yau(fun b len=>b=buf/\len=64)r/\ forall items,List.Forall2(YaU s bs)(block_rows++[YaL])items ->(forall q,List.In q items ->YaB s hp q) ->Yau(YPu bs hp items)r.
Theorem YetC {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->YHZ s bs pl rows n bo arr ->YetB s bs arr/\builder_indices_apart s.
Proof.
intros Low Before(hp&log&builder&buf&items&H&J&Buf&Tables&Start&Fit&Bl&Gr&ND&Bounds).
destruct(YetA s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
split;[|exact(YesZ s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite<-(Yv9 s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.
    End Qb5U.
Module Qb5V.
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
Import QhI Qag QbY Qab Qat QfS Qas Qa9.
Import alignment.
Import QfS Qb5 QI0.
Example fresh_keeps_storage_global:forallb(Qag.entry_ok(Yag true)Ye8M)(functions guestAst)=true/\ keeps_key(Yag true)Ye8M Qc4.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
  End Qb5V.
Module Qb5W.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG Qei.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan Qag QbY Qab Qaz Qbi Qat QfS QbV Qa0 Qas QbO Qc2 QjP Qei Qa9.
Import alignment.
Import QJi QKC Qcx QfS Qau QhF QcC Qb5 QI0 QdO Qgq Qkv Qmu Qauq QeX QeH QiL QEf QauT Q5B QbV Qa9 Qb57 Qp9 Qb5U Qb5V Qb5C Qb5T Qe2.
  Definition YetD {F}(s:state 64 F)hp segments records zones:=forall r,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) ->YaB s hp r ->YvK segments records zones r.
  Definition YetE {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones, (YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell) /\ YesJ s bs pl rows n bo arr tx log builder buf segments records zones.
Theorem YetF {F}(s:state 64 F)bs pl rows n bo arr:sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr ->YHZ s bs pl rows n bo arr ->exists hp directory last buf,let parts:=Y9V directory last hp in YetD s hp parts(fun _=>False)(fun _ _ _ _=>False) /\ YcW s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ YxE directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y66 s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcP parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcP parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp&log&directory&buf&items&H&Journal&Buf&Built&Place&Fit&Rows&Group&Unique&Bounds).
destruct(Ye8Y s directory buf hp Built ltac:(lia))as(last&Name&Index&Gap&After&Empty).
set(parts:=Y9V directory last hp).
assert(Located:88<=w2n directory/\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->YcP parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(Yet9 s directory buf hp ltac:(unfold sourceBase in*;lia)Fit Built)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(LastAc:last=Yo ac).
{ destruct YesX as(Nf&_);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(Yo ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(Yo st))by(destruct(Ss(Yo st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:Yo r=Yo st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(YuG s hp r Ready b len Segment)as Earlier.
pose proof(Yh1 _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite E0 in Earlier;unfold parts,Y9V;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+intros b len(L&S&E&_);auto.
+split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+split.
*intros old B R;destruct(Yv9 s hp hp bs _ items old Rows B(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready&Apart).
pose proof(Yh1 _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
assert(S:YbE bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold YbE;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y9V,YU in*;destruct A;repeat split;try lia.
*intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yo r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yo r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(YuG s hp r Ready b len Segment)as Earlier.
pose proof(Yh1 _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front&Width&End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+split.
*apply Protected;unfold parts,Y9V,sourceBase in*;repeat split;lia.
*split.
-- apply Protected;unfold parts,Y9V;repeat split;lia.
-- split.
++apply Protected;unfold parts,Y9V;unfold sourceBase in Low;repeat split;lia.
++intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YG)with 2701132496 in Floor.
unfold parts,Y9V,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
  Theorem YetG {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YJT s bs pl rows n bo arr ->YcW s hp0 directory parts records zones ->Y66 s hp0 bs parts records zones ->YetB s bs arr ->YetD s hp0 parts records zones ->YxE directory records zones floor ->floor<=w2n hp0 ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->YcP parts records zones bs 80 ->YcP parts records zones cell 8 ->YcP parts records zones keybuf 64 ->YcP parts records zones(YE bs)52 ->exists tx log,Yn s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ YetE t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(Ys3 start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPJ start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcmC t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YcyC s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(Ycy6 s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.
destruct(Ye9y start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yn in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=YqW parts hp stop).
assert(Progress:YpJ hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->YcP more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:Ya6 t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(Ycy2 s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs&bufs&st&Hs&Bufs&SIndex&SWidth&SOrder&SReady&SScratch&SApartAll).
unfold Yn in Hs;rewrite H in Hs;injection Hs as<-.
rewrite Buf in Bufs;injection Bufs as<-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yv9 t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yv9 t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists st;split.
+rewrite(Yao _ _(proj1 fresh_keeps_storage_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_storage_global)_ _ Run);exact SIndex.
+split;[exact SWidth|split;[exact SOrder|split]].
*destruct SReady as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes st)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yh1 s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YD in Cell;apply Cells;lia.
*split.
2:{ exact(conj SScratch(YeBy s hp st parts records zones more records zones SReady(SView st SIndex SReady)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(SApart b len c k(or_introl Pfx)Seg).
-- exact(SApart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YcmE t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydw t hq q b len Rq Sq);pose proof(Ydw s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeBy s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier)) (proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(YcmE t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(YuG t hq q Rq b len Seg)as Low.
pose proof(Ydw t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(Y1i hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(Y1i hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(Y1i hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(Y1i hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yv9 t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yv9 t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yao _ _(proj1 fresh_keeps_index_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yh1 s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YD in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeBy s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YcmE t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydw t hq q b len Rq Sq);pose proof(Ydw s hp r c k Ready Seg);right;lia.
Qed.
End Qb5W.
Module Qb5X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qau Qaz Qcb Qc4 Qcx Qas QG QN QT QJ Qaf QQ Qai Qae QaB.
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
Import Parameters.
Import QdO QeH Qp9 Qqh QhF QcM QJ Qae Qai Qab QQ QG QN QT Qaf Qag.
Open Scope N_scope.
Import Qcb QdO QeX QcM QhF QeH Qp9 Qat QI0 QjP Qb5V Qb5D QbV Qnx Qb5E Qb5I Qb5W Qb5U.
  Definition Y8v {F}(s:state 64 F)bo arr pl rows n bs cell:=YeAg s pl rows n bs/\(exists idx,YE9 s bo arr idx) /\YJT s bs pl rows n bo arr/\ exists hp directory parts records zones keybuf floor,YcW s hp directory parts records zones/\ Y66 s hp bs parts records zones/\ YxE directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YE bs)+64<=w2n arr+128/\ YcP parts records zones bs 80/\ YcP parts records zones cell 8/\ YcP parts records zones keybuf 64/\ YcP parts records zones(YE bs)52/\ YetB s bs arr/\YetD s hp parts records zones/\builder_indices_apart s.
Lemma YetH {F}(s:state 64 F)bo arr pl rows n bs cell:Y8v s bo arr pl rows n bs cell ->YbR s bo arr pl rows n bs cell.
Proof.
intros(A&B&C&hp&directory&parts&records&zones&keybuf&floor&D1&D2&D3&D4&D5&D6&D7&D8&D9&D10&_).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.
Lemma YetI {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YetE s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->YYg s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones& (Dir&Snap&Ix&Floor&Bound&Regions) &St)Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.
  Lemma YetJ {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YJT s bs pl rows n bo arr ->YetB s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run(hp&log&buf&old&ai&H&_&_&_&_&_&_&_&_&_&Ga&_&_&Ra&_) (hs&bufs&si&Hs&_&Gs&_&_&Rs&_)Ap.
unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
destruct(Ys3 start s t lower M B At U P Cut Run)as(base&Hb&_& (_&Dom&Byte&Older)).
unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
assert(Kept:forall r,YaB s hp r ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(Ydw s hp r b len R Seg)as(L&E);pose proof R as(Lo&_).
apply Older;unfold YD in Cell;unfold sourceBase in Lo;lia. }
exact(Yesc s t ai si hp hp hp hp Ap Ga Ra Gs Rs(Yao _ _(proj1 fresh_keeps_index_global)(_,s)Code(proj2 fresh_keeps_index_global)_ _ Run)(Yao _ _(proj1 fresh_keeps_storage_global)(_,s)Code(proj2 fresh_keeps_storage_global)_ _ Run) (Yese s t hp ai Ra Dom Byte(Kept ai Ra))(Yese s t hp si Rs Dom Byte(Kept si Rs))).
Qed.
Theorem YetK {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YSp system)s ->evaluate(YSp system,s)=(Some(panSem.Return rv),t) ->Y8v s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YSp system)s(Ydv system)mid/\ evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydv system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ YYg mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaG Qc4.fresh_tx_call(Ydv system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeAl start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(YetH s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key&SIx&SView&Apart).
destruct(YetG start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views SIx SView Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(YetI _ _ _ _ _ _ _ _ _ _ _ _ _ Active(YetJ start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End Qb5X.
Module Qb5Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QFD Qb5I.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yj t=Yj s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya6(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yesq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
  End ActiveAccountLookup.
End Qb5Y.
Module Qb5Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD Qby QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Import Qb5Y.
Local Opaque evaluate Yi guestAst.
Import QLA Qb5I Qb5Q.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
  End ActiveAccountLookup.
End Qb5Z.
Module Qb5a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QFD QdO Qas Qcx Qaz QEC Qab QN QT QJ.
Open Scope N_scope.
Import Qb5Z.
Local Opaque evaluate Yi guestAst.
Import Qr5 Qb5I Qb5Q Qb5R.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
  End ExternalCode.
End Qb5a.
Module Qb5b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcx Qas QkI Qave Qan Qb9 QG QN QT QJ Qaf QQ QY Qai Qab Qah Qc7 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import Qavf Qb5Q Qb5R Qb5S.
  Import Qb5a QyJ Qau QhW Qh9.
  Theorem YetL input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out after_block_read u ->Ya6 u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->forall a,YD tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
destruct(YGE input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YkW u fin a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
End Qb5b.
Module Qb5c.
Import Qas.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qc2 QbO QeO QbE Qcx Qio Qaz.
Import alignment.
Import Qazq Qb5L Qb5M QeO QcH Qio Qau.
  Theorem YetM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcI addr(record_key_size row)a ->exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\YD b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(Yea8 en fin bs pl rows n bo arr tx log builder false row(Yo item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done&Peer&Words).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j&tab&Ij&Gj&Cx);change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' &Ir&Or).
apply(Peer r' tab x Ir);[change(Yl(Yj en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(Yesx s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity)Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qb5c.
Module Qb5d.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 Qac QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac7 Qcx Qaz QD1 QuW QdO QiL QrT Qauj Qaul Qgq QTm Qc2 QbO Qx6 Qb5E Qb5G.
  Import Qb5M Qb5N Qb5c Qio Qaa.
  Theorem YetN {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YE bs in mapped s ->YcW s hp tab segments records zones ->Ya6 s bs pl rows n bo arr tx log builder ->Yesa s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Yyy segments buf 52 ->YeAC records zones buf 52 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\YcW t top tab more records zones/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\Ya6 t bs pl rows n bo arr tx log builder/\ Yesa t bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s t bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall a,YD tx 72 a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
refine(YeBn s t hp tab segments records zones buf rv(fun x stop more=>Ymp x stop bs pl rows n bo arr tx log builder more records zones/\ Ya6 x bs pl rows n bo arr tx log builder/\ Yesa x bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s x bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\ (forall a,YD tx 72 a ->memory x a=memory s a) /\ (forall a,journal_header s tx a ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&TxKept&HdKept).
assert(Keep:Yeh x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(YeAM x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y9m x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(Yesg x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y9m s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(Yesg s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeAM s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeBq u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(Yeso u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split.
++intros a L E.
destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
++split.
**intros a In.
destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
**intros a(j&tb&Ij&Gj&Ca).
destruct(Yet3 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(YetM u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&_&Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:Yl u tx j=Word tb).
{ unfold Yl in*;rewrite W;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
End Qb5d.
Module Qb5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJR Qxc QeH QeB QdO Qas Qcx Qaz QEC QeO QHD Qkt Qc7 QaU Qab Qic QaY QyJ Qb9 Qah Qan Qrq Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb5M Qb5Y.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QFD Qb5H Qb5I.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yj t=Yj s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya6(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yesq s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=active_catalog_at_frame_pair.
  Theorem YetO {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,Yesy bs tx x y ->observe x ->observe y) ->mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->active_catalog_pair y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(Yet2 x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaG(YeEI true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykz _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YetP input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yesy bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YetO s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6P input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeW en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(Yesp input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qb5e.
Module Qb5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD QxE Qu2 Qfv Qaw QbC Qby QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb5Y Qb5M Qb5N Qb5e Qb5Z Qae.
Local Opaque evaluate Yi guestAst.
Import QLA Qb5I Qb5P Qb5Q.
  Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
  Theorem YetQ input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yesy bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site,Witness.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YetP bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yaa _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(Yet8 start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low&Early)|[(Lo2&Hi2)|(j&tb&Ij&Gj&Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(Yet3 b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' &Hp' &_&Hi' &_).
unfold Qae.Yn in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as<-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qb5f.
Module Qb5g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QJN QeX Qu4 QFD Qfv Qe2 QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Import Qb5Z Qb5M Qb5d Qb5f Qb5a.
Local Opaque evaluate Yi guestAst.
Import Qr5 Qb5I Qb5Q Qb5R.
  Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YYg s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
  Theorem YetR input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ytw s ->active_catalog_pair s ->evaluate(Ytw,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t/\ Yesy bs tx s t.
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YetN s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_&_&TxK&HdK).
split.
2:{ intros a[(Low&Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(YdZj s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YetS input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog_pair s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,Yesy bs tx x y ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YetQ bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YetR input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qb5g.
Module Qb5h.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcx Qas QkI Qave Qan Qb9 QG QN QT QJ Qaf QQ QY Qai QU Qaz Qab Qah Qc7 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import Qavf Qb5I Qb5Q Qb5R Qb5S.
  Import Qb5a QyJ Qau QhW Qh9 Qb5b Qb5g Qb5M Qb5N Qaa Qae QbO Qc2 QZ.
  Lemma YetT {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:Ya6 s bs pl rows n bo arr tx log builder ->journal_header s tx a ->exists hp,Yn s hp/\w2n bs+80<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros G(j&tb&Ij&Gj&Ca).
destruct(Yet3 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp&H&Lo&Hi&Ap).
assert(Pre:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem YetU input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out after_block_read u ->Ya6 u bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YetT u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp&Hp&Lo&Hi).
pose proof Tables as(hp' &os&fs&Hp' &_&High&_&_&BsG&_).
unfold Yn in Hp,Hp';rewrite Hp in Hp';injection Hp' as<-.
destruct(YGE input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
apply(YkW u fin a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
Lemma YetV {F}(x s:state 64 F)tx a:w2n tx+72<dimword 64 ->(forall b,YD tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j&tb&Ij&Gj&Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold Yl in*;rewrite K;[exact Gj|unfold YD;rewrite Yq by lia;lia].
Qed.
Theorem YetW input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out ext_body s ->Ya6 s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->YYg s bs pl rows count bo arr tx log buf cell directory floor ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (Ya6 t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\ YYg t bs pl rows count bo arr tx log buf cell directory floor) /\ forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs&os&fs&Hs&_&HighS&_&TxS&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(YetS bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv(fun x=>forall a,YD tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+exact(eq_trans(Keep a(or_intror(or_intror(YetV x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn&_)WTime Witness Seen a[In|Ha].
+rewrite<-(Seen a(or_introl In));exact(YetL input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+rewrite<-(Seen a(or_intror Ha));exact(YetU input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(YetV en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qb5h.
Module Qb5i.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qas QkI Qave QN QT QJ Qab Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import Qavf Qb5Q Qb5R Qb5S.
  Import Qb5a Qb5h Qb5M Qau Qab.
  Definition YMJ {F}(x y:state 64 F)(tx:word 64):=forall a,YD tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma YMK {F}(x y z:state 64 F)tx:w2n tx+72<dimword 64 ->YMJ x y tx ->YMJ y z tx ->YMJ x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(YetV y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma YetX {F}(x y:state 64 F)tx:Yj y=Yj x ->YMJ x y tx.
Proof. intros E a _;change(memory(Yj y)a=memory x a);now rewrite E. Qed.
Lemma YetY {F}(x y:state 64 F)tx:memory y=memory x ->YMJ x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma YetZ {F}(x:state 64 F)tx:YMJ x x tx.
Proof. intros a _;reflexivity. Qed.
End Qb5i.
Module Qb5j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QaE Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ Qx2 QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qaa Qqb.
Import alignment.
Import QeR QaQ Qwr Qqf Qbe QJk Qbm.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl Qa0 QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker QBA.
Import Qab Qat QaD QcU QQy QaJ QRo QQ4 QSM Qbi QJ2 QPU.
Import QQ9 QSH QbE QS5 QTj QQq QSp QTz QNo QS0 QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn Qyg QaT Qa0 QUe QDW QO7 Qve QUx QGH QKe QHX QjJ QCJ QRY QnT QTo Qb05 QUy QBm QRw QN8 QLU Qau Qx2 Qaa Qby QeR Qbh Qb06 Qb08 Qb14 Qb15 Qko.
Local Opaque Yi guestAst evaluate.
  Definition Yeta {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbQ/\ YRD s tx floor log kbuf address prior(w2n rn) /\ Yuc s log(w2n rn)(Yx1 s tx address prior) /\ Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\YvC s tx log/\ Yv0 s bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,YgF prior p ->exists q,List.In q L/\Yo q=p).
  Definition Yetb(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):= (b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YP) \/exists q,List.In q G/\YV q b len.
    Theorem Yetc {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yhe en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydn en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yo q<>Yo m) ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q(inners++items) /\YV q b len) ->YD b len x ->memory fin x=memory en x) ->Yhe fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm/\ Yv0 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Gall:Ydn fin stop owns(inners++items)).
{ apply(YlZ en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,YD bs 80 x \/YD tx 72 x \/YD msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YD in*;lia. }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaU fin bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaU fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaU fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:Yhe fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YeXn en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(YxY fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydo fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yl s tx off=Word(Yo r) ->YaT s hp r ->YV r b len ->YD b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,YgF rws ptr<->YgF prior ptr) ->Yo outer=address ->YnR s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->YV r b len ->YD b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64)off:w2n i<YbQ ->w2n log+YP<=dimword 64 ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off.
Proof.
intros I Fit O;destruct(YzS log i I Fit)as(Ps&Es);unfold Yl;apply Keep;right;right;right.
unfold YD;rewrite Yq by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->Yl t tx off=Yl s tx off.
Proof. intros Fit O;unfold Yl;apply Keep;right;left;unfold YD;rewrite Yq by lia;lia. Qed.
Lemma rjk_afootW c r:Ymi s log c hp r ->c<=YbQ ->w2n log+YP<=dimword 64 ->Ymi t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key&K8&st&A1&A2&B1&B2&Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
  Theorem Yetd rn o2 f2 w2:FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=YbQ ->YRD s tx floor log kbuf address prior(w2n rn) ->Yuc s log(w2n rn)(Yx1 s tx address prior) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YvC s tx log -> (forall p,YgF prior p ->exists q,List.In q L/\Yo q=p) ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->Yv0 t bs pl rows n bo arr tx log builder msg fence first L ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yeta t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Ydo s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:YvC t tx log).
{ apply(YeY4 s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydo s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeJb s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+exact(rjk_afootW _ outer Keys Cap Fit).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qb5j.
Module Qb5k.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb5j QUe QGH QeR QcM QbO Qc2 Qb3 QaD Qat QnT QaE QKe QxH Qdr QZ.
Import ListNotations.
Open Scope N_scope.
Theorem Yete {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:Yhe s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->YRD s tx floor log kbuf address[]0 -> (forall off,List.In off[16;48;64] ->exists tab,Yl s tx off=Word tab/\YeB s tab) ->Yeta s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:YS bs pl rows count bo arr tx log builder fence first log YP).
{ unfold YS,Yai,YdP,YbE,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=YeYN s bs pl rows count bo arr tx log builder msg fence first(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))Own Count Empty).
unfold Yeta;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj(N.le_0_l _)(conj Directory(conj(YeK0 _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);exact Group.
- intros p(q&Bad&_);contradiction.
Qed.
End Qb5k.
Module Qb5l.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb5j QaJ QaD Qat QnT QaE QxH Qdr QZ.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import Qb5k Qaxf QaT QbE Qa0 QaL Qa9 QaQ QLU QBA.
Theorem Yetf {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:Ydg s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+YP<=w2n address ->FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 32=Word address ->Yan s address 24(n2w 0) -> (forall off,List.In off[16;48;64] ->exists tab,Yl s tx off=Word tab/\YeB s tab) ->exists hp old fresh warm,Yeta s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybv s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yo outer))in Slot.
assert(address=Yo outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
destruct(YeJP s hp outer(proj1(proj1 Group outer I))Zero)as(Row&Empty&Terminal).
assert(Dir:YnR s tx hp log kbuf outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
exists hp,old,fresh,warm;refine(Yete s bs pl rows count bo arr tx floor log kbuf(Yo outer)builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y8M s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));[lia|intros i Lt;lia|apply YeJk|intros r[]].
Qed.
End Qb5l.
Module Q80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC Qcx QaT Qas Qab QN QT QJ QZ Qat QaL Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qb5M Qb5N Qa9 Qat Qdw QaD Qap Qaa.
Import Parameters.
  Import Qb5O Qb5i Qb5M Qb5h Qb5N Q6E Qdr QaL QaE QxH Qaa Qau QaD.
Definition Yetg {F}(x:state 64 F)(log:word 64):=FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
  Definition YHc {F}(x:state 64 F)(tx log address:word 64):=Yetg x log/\w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\w2n address+88<=scratchStart/\ Yl x tx 32=Word address/\Yan x address 24(n2w 0) /\ forall off,List.In off[16;48;64] ->exists tab,Yl x tx off=Word tab/\YeB x tab/\w2n tab+88<=scratchStart.
Lemma Yeth {F}(m after x:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns address: (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->YaV after bs tx msg fence first owns ->Ya6 after bs pl rows n bo arr tx log builder ->YNN after tx log address ->YMJ m after tx ->YMJ m x tx ->memaddrs x=memaddrs after ->Yetg x log ->YHc x tx log address.
Proof.
intros Cover Own G(AF&LF&_&_&_&Slot& (Dm&Leaf) &Roots)Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,YD tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':YD tx 72 a \/journal_header m tx a)by(destruct H as[In|Ha];[left;exact In|right;exact(YetV m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->Yl after tx j=Word tab ->off+8<=88 ->w2n tab+88<=scratchStart/\Yl x tab off=Yl after tab off).
{ intros j tab off Ij Gj Off.
destruct(Yet3 after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp&_&Lo&Hi&_).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->YD tab 88(tab+n2w o)%w)by(intros o O;unfold YD;rewrite Yq by lia;lia).
split.
- destruct(Yet4 after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S&_).
rewrite Yq in S by lia;lia.
- unfold Yl;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->Yl x tx off=Yl after tx off).
{ intros off O;unfold Yl;apply K;left;unfold YD;rewrite Yq by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto)Slot ltac:(lia))as(AS&A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p&Gp&Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS&P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold YeB in*;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma Yeti {F}(x y:state 64 F)tx log address:YHc x tx log address -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YHc y tx log address.
Proof.
intros((Z&J&C) &AF&LF&AS&Slot& (Dm&Leaf) &Roots)Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->Yl y tx off=Yl x tx off).
{ intros off O;unfold Yl;apply Low;rewrite Yq by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold Yetg;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold Yl in*;rewrite Low;[exact Leaf|rewrite Yq by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p&Gp&Rp&PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold YeB,Yl in*;rewrite Low;[exact Rp|rewrite Yq by lia;lia]|exact PS]].
Qed.
End Q80.
Module Qb5m.
Import QaV Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap QQ Qby Qab.
Import QJ.
Open Scope N_scope.
Import Qfx Qfa.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QnT Qas QyS QlK Qa4 QeG QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:forallb(fun k=>forallb(preserves_key k 7)Y5d)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yetj {F}(s t:state 64 F)op fuel r:mapped s ->Ya s(strlit "op")op ->Yyl YcN fuel op=true ->evaluate(dispatcher,s)=(r,t) ->Yah r ->forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(Yd94 dispatcher s P _ YcN _ M fuel op s t r Check Arg(reached_root _ _)eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YCc f Checked))as K.
exact(eq_trans(YbM key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
End Qb5m.
Module Qb5n.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qby Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas Qa4 QeG.
Import Qb5m ProtectedGlobal.
Example push_rollback_keys_checked:forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qb5n.
Module Qb5o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QBm QSu.
Local Opaque Yi guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
  End ChildArm.
End Qb5o.
Module Qb5p.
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
Import QJ Qab QT QN Qgk.
Open Scope N_scope.
Import Parameters.
Import Qf0 QaH Qa3 FrameIterationWork Qb7 QaP Qbp.
Local Opaque Yi guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,Yj y=Yj x ->J x ->J y.
    End RollbackDriver.
Lemma Yb4E:driver=Dec(strlit "go")One(Const(n2w 1))(Seq Yce(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma Yetk {F}(u:state 64 F)w:eval u Yap=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->Yam Yap u=true.
Proof.
intros G N C;unfold Yam;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
  Theorem Yetl {F}(s:state 64 F)p a:reached driver s p a -> (p=driver/\a=s) \/(p=Seq Yce(Return(Const(n2w 0))) /\a=Ydf s) \/p=Return(Const(n2w 0)) \/ (p=Yce/\driver_prefix s a) \/exists x,driver_prefix s x/\Yam Yap x=true/\reached YR(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> &Px)|(x&Px&On&Rx)]]]].
+rewrite Yb4E in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _|-_=>cbn in H;injection H as<- end.
right;left;split;reflexivity.
+inversion C;subst.
*right;right;right;left;split;[reflexivity|constructor].
*right;right;left;reflexivity.
+inversion C.
+change(child_run(While Yap YR)a0 q u)in C;inversion C;subst.
*right;right;right;right;exists a0;split;[exact Px|split;[eapply Yetk;eassumption|apply reached_root]].
*right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue|-_=>destruct O as[E0|E0];subst end; [|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(Yai2 _ _ _ H)end].
eapply prefix_next;[exact Px|eapply Yetk;eassumption|eassumption].
+right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qb5p.
Module Qb5q.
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
Import QJ Qab QT QN QU Qgk.
Open Scope N_scope.
Import Parameters.
Import QaZ FrameIterationWork QM9 Qgl QKF Qdz QfD Qlx.
Local Opaque Yi guestAst evaluate.
  Theorem Yetm {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->exists ep,reached Ybo mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\ (Ya fin(strlit "go")(n2w 0) \/ (eval ep Yl5=Some(ValWord(n2w 0)) /\reached Ybo mid Ygx ep/\evaluate(Ygx,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzP YIp panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya5 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybo mid YIp mid).
{ change(reached(If YzP YIp panLang.Skip)mid YIp mid).
eapply reached_child;[apply reached_root|exact(branch_run YzP YIp panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybo mid(Seq epilogue_call YWR)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybo mid YWR ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YWR in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep Yl5)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(YbMy ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run Yl5 YoO Ygx ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qb5q.
Module Qb5r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz QaD Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QaD QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY.
Import QBm Q7U Qb5o QazL FrameIterationWork QaH Qbp Qa3 QaP.
Local Opaque Yi guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End DriverRollback.
End Qb5r.
Module Qb5s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QbQ Qap.
Definition Yetn {F}(s:state 64 F):=exists ev rec,empty_word s/\YF s ev/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
End Qb5s.
Module QpW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QtS QfO Qht Qb5 Qae Qaa Qaw7 Qadk QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yzh:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeto {F}(start h t:state 64 F)lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->owns fence(w2n first-w2n fence) ->registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbA h msg -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA t msg) /\ forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(YeFC start h t lower child msg rv Yzh registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(proj1 Heat)as(hp&old&fresh&warm&Ptr&Al&High&_&_&_&MsgEnd&End&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(YIH h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp(path_mapped _ _ _ _ M At)Heat Ix Region Ptr Top Al(conj(N.le_refl _)High) (fun k I=>Keys k(or_intror I))Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QpW.
Module QT5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qnw QnV QZ Qka QaV QpW QEN Qhi.
Definition Yetp {F}(s t:state 64 F) := (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_stack_push))Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yetq {F}(s t:state 64 F)ev base sp cap fp top r:mapped s ->YH ev ->YF s ev ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word cap ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n top -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yetp s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+split.
*intros k In;exact(globals_check_sound k _(Yuj k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*intros a Before;apply(Y2j s t ev base cap sp rv M Fr Ev Base Sp Cap Room(proj2 Limit)ltac:(lia)Width Run a).
-- left;lia.
-- exact(Yrv ev 16 a Fr ltac:(lia)ltac:(lia)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*pose proof(Yd9C s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _(Yuj k 6)_((proj1(forallb_forall _ _))push_registered_keys k In)s t _(proj1 M)Run).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QT5.
Module QRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qbt QaG QJ QN QT QT5 QpW Qap Qcf QQ ProtectedGlobal Qag Qf2 QdF QcK Qbf QdG Qfc Qk2 QzW Qrv QSZ Qeh Qcu SiteTracker QcI QoD QaV QBE.
Open Scope N_scope.
Definition Yetr:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition Yets(p:prog 64):bool:=match p with|panLang.Store e _=>match Ykr e with Some _=>true|None=>false end|_=>false end.
Local Example helpers_checked:forallb(fun f=>YeU f&&YnL f&&ev_stores_fit(params f)(Ypj f) &&checked_frame_control Yets(arithmetic_reader 5)(Ypj f) &&forallb(fun k=>globals_check k(routine_keeps_global k 3)(Ypj f))Yzh)Yetr=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yett {F}(x z:state 64 F)f args body ls rt r ev:Ydz Yetr f=true ->mapped x ->YF x ev ->YH ev ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yetp(set_locals ls(dec_clock x))z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g&In&Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet&Active) &Fits) &Checked) &Keys).
pose proof(YF6 x f args body ls rt(proj1 M)Enter)as Name;rewrite<-Name in Fits,Checked,Keys.
destruct(YcD x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(en:=set_locals ls(dec_clock x))in*.
split.
- intros k InK;exact(globals_check_sound k _(Yuj k 3)body(proj1(forallb_forall _ _)Keys k InK)en z _(proj1 M)Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(Y2S body en P(proj1 M)Yets(arithmetic_reader 5)_ _ body Checked en z _(lr0 _ _)Run Logic.I eq_refl).
+intros q u name actual p locals sh At Here Read(vs&Args&Look&Tick)t v Body Word.
pose proof(Ydb body en q u(proj1 M)At)as Cu;rewrite Cu in Look.
pose proof(Yb3 5 name Read vs p locals sh Look(set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+intros q Good u t o At E End Word;destruct q;cbn[Yets]in Good;try discriminate Good.
destruct(Ykr e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[exact Word|].
refine(eq_trans _ Word);refine(YEB _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(YCw _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
pose proof(proj2(Yaf _ _ Closed body en _ _(proj1 M)Keep(Y8 _ _ _ _ At)))as G.
rewrite(Yd9U u e k ev dst Off(eq_trans G Ev)Dst).
apply(YcMo ev a(w2n k)(flatten val)Record).
*rewrite<-LENGTH_length;exact(YeQy body en u(params f)e e0 k val Fits(QzW.entry_sok x f args body ls rt(proj1 M)Enter)At Off Val).
*left;destruct Record;lia.
Qed.
Definition Yetu f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem Yetv {F}(x z:state 64 F)f args body ls rt r:Yetu f=true ->mapped x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yetp(set_locals ls(dec_clock x))z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,Yb5r f key/\~List.In key Yzh/\YeU f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key&Decl&Away&Quiet).
destruct(YcD x z f args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Decl Look)as(mark& -> &Arg& ->).
destruct(Yb5p key(set_locals ls(dec_clock x))z mark rv Arg Run)as(G&W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End QRp.
Module Q9m.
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
Import Qh6 QQ QbQ Qaa Qab Qap.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal QU Qae QQ.
Import Parameters.
Import QfP Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import Qh6 Qaa QbQ QT5 QMz Q6P QcG.
Lemma Yetw {F}(s t:state 64 F)child rec err ret:mapped s ->empty_word s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return ret),t) ->Yetp s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(Ypr s t child rec err ret Ysi handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
split;[intros k In;apply Keys;cbn in*;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom&Top&_);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yetx {F}(p:prog 64)(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop) (watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yetp s t ->evaluate(p,s)=(r,t) ->Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(Keys&Words)Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_&_&Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Q9m.
Module Q2V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qbt QaG QJ QN QT QT5 QpW Qap Qcf QQ ProtectedGlobal Qf2 QdF QcK Qk2 SiteTracker QaV.
Open Scope N_scope.
Import QbQ QRp Qfa Qh6 Q9m Qb5s Qvq QbI.
Inductive finish_action:=finish_free|finish_local|finish_stack|finish_copy|finish_exception|finish_other.
Definition YB9 f:=if Yetu f then finish_free else if Ydz Yetr f then finish_local else if bool_decide(f=strlit "stack_push")then finish_stack else if bool_decide(f=strlit "memcpy")then finish_copy else if bool_decide(f=strlit "frame_exception")then finish_exception else finish_other.
Definition Yety {F}(x:state 64 F)args:=forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\scratchStart<=w2n d.
Definition Yetz {F}(x:state 64 F):=exists ev rec,YF x ev/\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Lemma Yeu0 {F}(x:state 64 F):empty_word x ->Yetz x ->Yetn x.
Proof. intros E(ev&rec&Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition YRC {F}(x:state 64 F)f args:=match YB9 f with|finish_free=>True|finish_local=>exists ev,YF x ev/\YH ev|finish_stack=>exists ev,YF x ev/\YH ev/\Yd95 x ev|finish_copy=>Yety x args|finish_exception=>Yetz x|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(Yh guestFn_memcpy))Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yeu1 {F}(x z:state 64 F)f args body ls rt r:mapped x ->empty_word x ->QJ.entry_call x f args body ls rt ->YRC x f args ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yetp(set_locals ls(dec_clock x))z.
Proof.
intros M Empty Enter;unfold YRC,YB9;destruct(Yetu f)eqn:Rel.
{ intros _;exact(Yetv x z f args body ls rt r Rel M Enter). }
destruct(Ydz Yetr f)eqn:Helper.
{ intros(ev&Ev&Fr);exact(Yett x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev&Ev&Fr&base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hi&Lo&Floor&Order).
destruct(YFr x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(Yetq(set_locals ls(dec_clock x))z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(Same:body=Yh guestFn_memcpy).
{ unfold lookup_code in Look;rewrite YdN7 in Look;destruct(_&&_)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _(Yuj k 6)_(proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x))z r(proj1 M)Run).
- intros a Low;assert(Avoid:YdN8 x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N&Bound&D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(Yh0 _(set_locals ls(dec_clock x))a(proj1 M)(YdN9 x args _ ls rt a(proj1 M)Enter Avoid) (Yh guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev&rec&Ev&Cur&Fr&Low&Gap)Run Flow.
assert(Quiet:YeU(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(YcD x z _ args body ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ D Look)as(err&_&Arg& ->).
exact(Yetw(set_locals ls(dec_clock x))z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Q2V.
Module QR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QJ QN QT Qap Qcf QQ ProtectedGlobal QdF QcK Qk2 SiteTracker QaV.
Open Scope N_scope.
Import QRp.
Import QU Qa7u QaDI Qvq Q2V QaV.
Local Opaque evaluate Yi guestAst.
Definition Yeu2 {F}(x:state 64 F)args:=forall d src n,extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.
Lemma Yeu3 {F}(x z:state 64 F)args body ls rt r:mapped x ->QJ.entry_call x(strlit "memcpy")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yeu2 x args ->Yety x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(YcD x z(strlit "memcpy")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Run Good)as(v& ->).
destruct En as(vs&Args&Look&_).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YdN7 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(D:Ya en(strlit "dst")d)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya en(strlit "n")n)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YbiC en z d n v M D Nn Run)as Len.
assert(Fit:YZT d<dimword 64)by(unfold YZT;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(YbHV en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.
Lemma Yeu4 f:YB9 f=finish_copy ->f=strlit "memcpy".
Proof.
unfold YB9;destruct(Yetu f);[discriminate|];destruct(Ydz Yetr f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End QR9.
Module QpI.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qbo Qaj QN SiteTracker Qf0.
Open Scope N_scope.
Import Qfz QQ Qac Qbk.
Local Opaque evaluate Yi.
Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,Yx y=Yx x ->P x ->P y.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->Yhc root start P p f args.
Theorem Yeu5 p:Yfm leaf callee p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Proof.
induction p;cbn[Yfm];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|]end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as<- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+injection Run as<- <-;exact(IHp1 A s _ u Left Own L Flow).
+exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A&B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K&B);apply ProofBatch0063.Qfz.Ydgj;[exact same|exact K|auto].
- lazymatch goal with|- (match ?kind with _=>_ end)=true ->_=>destruct kind as[[dst[handler|]]|]end.
+intro Check;discriminate Check.
+rewrite andb_true_iff;intros(L&K).
apply ProofBatch0063.Qfz.Ydgl;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K&Q);apply ProofBatch0063.Qfz.Ydgk;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End Lexical.
Theorem YEx {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->ProofBatch0063.Qfz.Yyn root start P q) -> (forall q f xs,allow f=true ->YJ q f xs ->Yhc root start P q f xs) ->Yfm leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaX r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.Qfz.Yyn root start Lift root).
{ refine(Yeu5 root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(Y8 _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YI q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At(Get x Mx B Live)E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(Y8 _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At(Get x Mx B Live)En E Flow). }
intros r t Init E Flow.
exact(Get t(YI _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) (Plan start r t(lr0 _ _) (Pack start M eq_refl Init)E Flow)).
Qed.
Lemma Yqu {F} root(start:state 64 F)p u q v:lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End QpI.
Module Q9h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac Qaq QN QT Qgu Qdx Qbf Qaj Qab QG QQ QJ.
Open Scope N_scope.
Import QPs Qfz QpI SiteTracker Qac.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->Yhc root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->ProofBatch0063.Qfz.Yyn root start P h ->ProofBatch0063.Qfz.Yyn root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with|-P ?z=>exact(framed u z eq_refl Before)end.
Qed.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qfz.Yyn root start P(Assign Global k e).
Hypothesis store:forall de dv,Yec9(panLang.Store de dv)=true ->ProofBatch0063.Qfz.Yyn root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->YJ site f args ->Yhc root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p) ->Yfm leaf(YFY finish_allow)q=true ->ProofBatch0063.Qfz.Yyn root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Ms.
refine(YEx q s P leaf(YFY finish_allow)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb3 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdJ _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)))E).
Qed.
Theorem Yeu6:ProofBatch0063.Qfz.Yyn root start P(Yh guestFn_finish_child).
Proof.
refine(checked_finish_phrase(Yec8 YecA)_ _ return_finish_checked).
intros p Test;destruct(YecB YecA p Test)as[B|[(k&e& -> &K)|[(e& ->)|(tag&key&h&f&args& -> &Tg& -> &H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;match goal with|-P ?z=>exact(framed x z eq_refl L)end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YecA h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[Yec9]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Q9h.
Module Q9y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QBm QSu QPs Q2V QRp QyS QN QT QJ QnT ProtectedGlobal QcK Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yeu7:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(Ypj f))Yeu7.
Local Example nonjournal_finish:forallb(fun f=>match YB9 f with|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Import SiteTracker.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End Finish.
End Q9y.
Module Q7V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCR QU QQ QT QN Qa4 QT5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yeu8 {F}(call z:state 64 F)child rv:mapped call ->Ya call(strlit "child")child ->YKQ(memory call)child 168 264 ->YKQ(memory call)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->Yetp call z.
Proof.
intros M Child Ac St Run;destruct(YeX4 call z child rv M Child Ac St Run)as(_&Words).
split;[|intros;apply Words]. intros k Member.
refine(YbU k _(YbM k 12) (Yh guestFn_rollback_child_access)_ call z _(proj1 M)Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Q7V.
Module Qb5t.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa1 Qam QZ Que Qny QaA Qjf QdS QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Lemma Yeu9 {F}(s t:state 64 F)src rv:Ya s(strlit "src")src ->Yl s src 24=panSem.Word(n2w 0) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s/\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap&z&Read&Body& ->).
pose proof(YsQ s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq(While ?g ?b)_,?en)=_=>set(entry:=en)in Run;assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply Yqg in Run;subst last;split;reflexivity.
Qed.
Lemma YeuA {F}(s t:state 64 F)ev child src rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->Yl s child 136=panSem.Word src ->Yl s src 24=panSem.Word(n2w 0) -> (child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->evaluate(Yu2,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Store&Tail).
pose proof(YaL1 _ _ _ _ _ _(YdQ s _ ev 96 Ev)Store)as Keep.
destruct(Ybr _ _ _ _ Store)as(L&Gl).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
assert(S:Yl u child 136=panSem.Word src)by(unfold Yl;rewrite Keep by exact Apart;exact Src).
assert(N:Yl u src 24=panSem.Word(n2w 0))by(unfold Yl;rewrite Keep by exact Header;exact Count).
destruct(YrT _ _ _ _ _ _ Tail)as(args&b&ls&sh&out&z&Args&Look&Call&End).
change(extra.OPT_MMAP(eval u)[Yhb 136;YlN 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(Yhb 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(YlN 136))as[srcv|]eqn:R;[|discriminate].
injection Args as<-;pose proof(YsQ u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:Ya entry(strlit "src")src)by(unfold Ya;reflexivity);pose proof(Yeu9 entry z src out B N Call)as[Same Keys]end.
apply Yqg in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem YeuB {F}(s t:state 64 F)ev child logs src rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "child")child ->Yl s child 88=panSem.Word logs ->Yl s logs 8=panSem.Word(n2w 0) ->Yl s child 136=panSem.Word src ->Yl s src 24=panSem.Word(n2w 0) -> (child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->evaluate(YYl,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl&last&Read&Body& ->).
pose proof(YsQ s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&z&N&B& ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in*.
assert(Cl:Ya one(strlit "cl")logs)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YsQ one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr&v&P&More& ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i&w& [= <-] &Tail& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry Yaah=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq YoK Yu2,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[YoK evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:Ya entry(strlit "child")child)by(unfold entry,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(YeuA entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qb5t.
Module Qb5u.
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
Import QoT Qa1 Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import Qa2 QaK QJ.
Import Qap QaN Qaj Qdb ProtectedGlobal QaQ QgI QPS QcL.
Definition YeuC {F}(p tail:prog 64):=forall(s t:state 64 F)parent child ret,code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yi/\ FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\Ya u(strlit "child")child/\ globals t=globals last/\ globals u=globals s/\ (forall a,YC9 parent a ->memory u a=memory s a).
Lemma YeuD {F} i op q tail:List.In i[64;72;184;192] ->@YeuC F q tail -> @YeuC F(Seq(YaL4 i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Put&Rest).
destruct(Ybr _ _ _ _ Put)as(L&G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:Ya u(strlit "child")child)by(unfold Ya;rewrite L;exact Ch).
destruct(Next u t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C)Eu K Room Rest)as(z&last&T&Mem&Cz&Ez&Chz&Gz&Gs&Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(Yyk _ _ _ _ V)as(w& ->).
destruct(YbT _ _ _ _ _ _(YdQ s _ parent i Ev)V Put)as(_&_&Other).
apply Other,Sep,I.
Qed.
Lemma YeuE {F} tail:@YeuC F(YaL5 tail)tail.
Proof.
do 3(apply YeuD;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma YeuF {F} tail:@YeuC F(YaL6 tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&_&Body& ->).
set(entry:=set_var YaL2 v s)in*.
set(test:=If(Cmp Lower(Yhb 192)YaL3)(Assign Local YaL2(Yhb 192))panLang.Skip).
change(evaluate(Seq test(YaL5 tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(YiM test eq_refl entry _ _ Test). }
pose proof(YgH _(@Yh3 F)test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG:globals u=globals entry);exact Ev).
assert(ChU:Ya u(strlit "child")child).
{ unfold Ya;rewrite(Ybg(strlit "child")test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(YeuE tail u last parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Test)C)Eu ChU Room Body)as(z&fin&End&Mlast&Cz&Ez&K&Gz&Gs&Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qb5u.
Module Q89.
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
Import QoT Qam QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ.
Import Qa2 Qa9J QJ Qap Qaa QaQ QaMq QPS Qb5t Qb5u.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->YC9 parent a.
Proof. intros P Low i[<-|[<-|[<-|[<-|[]]]]]Eq;subst a;rewrite Yq in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->YiR(cells(YcOE child field handle count))(fun a=>~YC9 parent a).
Proof.
intros Fd H Kid P a[A|A]Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite Yq by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite Yq by lia;lia.
Qed.
Theorem YeuG {F}(s t:state 64 F)parent child logs tab ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->holds(YcOE child 88 logs 8)(memory s) ->holds(YcOE child 136 tab 24)(memory s) ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ (forall a,YC9 parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(YbO2 _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLC _ _ _ _ _ G Kid Sep Merge)as(Gl&_&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaL9 _ _ _ _ 192 Parent Ch Add)as(ps&cs&_&_&_&Other).
destruct(Ybr _ _ _ _ Add)as(Lw&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:Ya w(strlit "child")child)by(unfold Ya;rewrite Lw;exact Ch).
assert(Cmid:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First)Code).
destruct(YeuF YYl w t parent child ret(eq_trans(evaluate_code_invariant _ _ _ _ Add)Cmid)Ew Kw Room Repay)as(u&last&Finish&End&Cu&Eu&Ku&LastG&EntryG&Keep).
assert(Prefix:forall a,YC9 parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:Ywz(fun a=>~YC9 parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(YC9 parent a));tauto. }
destruct(Y7K _ _ _ _ W(collection_below_parent child 88 logs 8 parent ltac:(lia)ltac:(lia)Gap Room)Logs)as(_&Ptr&Len).
destruct(Y7K _ _ _ _ W(collection_below_parent child 136 tab 24 parent ltac:(lia)ltac:(lia)Gap Room)Table)as(_&Src&Count).
destruct(YeuB u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Q89.
Module QQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU QQ QT QN QT5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q89 Qka QaG Qap QaMq QaQ Qaa QZ.
Definition YeuH {F}(call:state 64 F)(parent:word 64):=exists child,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\ exists logs tab,w2n logs+24<=w2n child/\w2n tab+88<=w2n child/\ holds(YcOE child 88 logs 8)(memory call) /\holds(YcOE child 136 tab 24)(memory call).
Lemma YeuI {F}(call z:state 64 F)parent rv:mapped call ->YF call parent ->YH parent ->YeuH call parent ->evaluate(Yh guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->Yetp call z/\Yl z parent 216=Yl call parent 216.
Proof.
intros M Parent Fr(child&Ch&Gap&logs&tab&LogFit&TabFit&Logs&Table)Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(YeuG call z parent child logs tab rv(proj1 M)Parent Ch ltac:(change(dimword 64)with 18446744073709551616;lia)Gap LogFit TabFit Logs Table Run)as(G&W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in*;lia);cbn in*;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(Yrv parent i a Fr);[cbn in I;lia|lia].
- apply(Yrv parent 96 a Fr);lia.
Qed.
End QQW.
Module Qkj.
Import Base.
Import words.
Import panSem.
Import Qap Qaa QdX.
Open Scope N_scope.
Import Qa7.
Definition YeuJ(child a:word 64):=exists i,List.In i[8;16;232] /\a=(child+n2w i)%w.
Lemma YeuK child rec a:YH child ->w2n rec+104<=w2n child ->YeuJ child a ->Yfq child rec a/\w2n child<=w2n a.
Proof.
intros(_&Fit&_)Gap(i&I& ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(YdI child i j ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq||reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qkj.
Module Qb5v.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qayf Qa9 Qat Q86 QaL Qfg Qe6 Qab QbX Qek QU QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ QKz.
Lemma YeuL {F}(s t:state 64 F)hp item index key value:let r:=table_arrays_at item in let tab:=Yo item in Ybl s hp item ->Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->evaluate(Yh guestFn_htab_item,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord value])),t) ->exists count leaf,Yan s tab 24 count/\w2n index<w2n count/\ memory s(Yf8(array_order r)index)=Word leaf/\ key=(array_keys r+leaf*n2w(Qat.table_stride item))%w/\ memory s(Yb6(array_nodes r)leaf(n2w 8))=Word value/\ Ycg(Yaw item)(YV item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Yblb _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeNL _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(YeGh s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qat.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qb5v.
Module QMF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qat Qa9 Qab QT QJ.
Open Scope N_scope.
Import QaJ Qae Qau Qacp Qbm QeR Qa0 Qbi QaD.
Definition Yj7 {F}(en:state 64 F)bs tx msg owns(X:word 64->N->Prop):=forall hp old fresh warm,Yn en hp ->List.Forall2(YaU en bs)(block_rows++[YaL])old ->List.Forall2(YaU en tx)tx_rows fresh ->List.Forall2(YaU en msg)message_access_rows warm ->Ydn en hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->exists b n,X b n/\YD b n a.
End QMF.
Module Qb5w.
Import QaD QqA.
Import Base Classical.
Import words.
Import panSem.
Import QaJ Qbh QaR Qa0 Qae Qbi QbE Qat Qau QMF QeR Qdq Qbm.
Open Scope N_scope.
Definition YeuM {F}(en:state 64 F)bs tx msg owns(P:list table_instance->Prop):=forall hp old fresh warm,Yn en hp ->List.Forall2(YaU en bs)(block_rows++[YaL])old ->List.Forall2(YaU en tx)tx_rows fresh ->List.Forall2(YaU en msg)message_access_rows warm ->Ydn en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem YeuN {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:Y7 s bs tx msg fence first owns ->Yn s hp ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YeuM s bs tx msg owns X -> (forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydn s hp owns((os++fs)++ws) ->forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->YeuM t bs tx msg owns X.
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)H Grow Dom Byte Cov Frame.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:Ydn t stop owns((old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaU t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(Yif t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(Yif t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(Yif t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.
Theorem YeuO {F}(s t:state 64 F)bs tx msg fence first hp(stop:word 64)owns X:Y7 s bs tx msg fence first owns ->Yn s hp ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yj7 s bs tx msg owns X -> (forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydn s hp owns((os++fs)++ws) ->forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->Yj7 t bs tx msg owns X.
Proof.
apply(YeuN s t bs tx msg fence first hp stop owns(fun group=>forall a,Yi1 bs tx msg group a ->exists b n,X b n/\YD b n a)).
Qed.
End Qb5w.
Module Q98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qaa QZ Qgk QaG QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD.
Import Qap Qaa FrameIterationWork.
Import Parameters.
Import QeG Qam Qcs Qjc QcG Qby Qae Qad Q2V QRp QcK Q6P QU4 Qk2 QbX Qka.
Import alignment.
Import Qb3i QWs QeR Qbh QaJ Qa9 Q8u Qat QbM Qau Qad Qb5w Qbi Qbm Qa0.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YeuP(s:state 64 F)(dst:word 64)(size:N):=w2n packet<=w2n dst/\(forall hp,Yn s hp ->w2n dst+size<=w2n hp) /\ Yen2 s bs tx msg owns dst size/\ Yen3 s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem YeuQ(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YeuP s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes -> (Yl t ev 144=Yl s ev 144/\Yl t ev 216=Yl s ev 216/\YeuP t dst(w2n cap)) /\(YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original).
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(YdfO s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(Yaz YA(Yh guestFn_set_retdata)s)as(k&Work).
destruct(YdeX s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)as(_&Keys&_&Keep).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Yrv ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(YBr s bs tx msg fence first hp owns Tables Ptr)as(old&fresh&warm&Block&Tx&Warm&Gr&Recover).
assert(KeepLookup:forall os fs warm,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((os++fs)++warm) ->forall a,Yi1 bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YD in*;try lia;try(left;lia).
+destruct(proj1(proj1 G0 r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
+pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold YU in Far;destruct Far;[right|left];lia. }
assert(C:Yen3 t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(Yen4 s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)_ M Catalog Ptr Top(N.le_refl _)Tables Separated ltac:(lia)_(Keys _)(Keys _)Dom Byte Outside).
intros h parts records zones idx D Name Ready(Saved&Written&IX)Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i[144;216] ->Yl t ev i=Yl s ev i).
{ pose proof Fr as(Floor&Roof&_);change(w2n Yy<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?Yq in*by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+intros h H;unfold Yn in Top,H;rewrite Top in H;injection H as<-;exact Fit.
+split;[|exact C].
exact(YeuN s t bs tx msg fence first hp hp owns(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YU dst(w2n cap)b len)Tables Ptr(N.le_refl _)Dom Byte Separated KeepLookup).
- split;[split|].
+apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+destruct C as(h&parts&records&zones&o&f&ix&End&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Registered&_) &IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem YeuR(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YeuP s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(YeuQ s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Q98.
Module Qb5x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qk2 QbX.
Import alignment.
Import Qk3 QcF Qa9 Qat Qb5 QbM Qau QeB Q98 Qb5w QlO Qld QiL QayS QbV QcC QdO Qbh.
Theorem YeuS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:mapped s ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M(Tables&Catalog)Owned[H Top Al Grow BG TG Dom Byte Older]End Accounts Index.
pose proof Tables as(h&os&fs&ws0&Ptr&A&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold Yn in Top,Hh;rewrite Top in Hh;injection Hh as<-;exact End.
- split.
+refine(YeuN s t bs tx msg fence first hp top owns(fun group=>forall r,List.In r group ->forall b len,YV r b len ->YU hp size b len)Tables H(proj1 Grow)Dom Byte _ _).
*intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
right;exact(proj2(proj2(YcE s hp _ _ _ _ Live Base Wide b len Seg))).
*intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r&b&len&I&Seg&C)]]];unfold YD in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&Limit);lia.
+pose proof Catalog as(h&parts0&records0&zones0&o&f&ix&Hh&D0&_&_&_&_&_&Name&_&_&Ready&_).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as<-.
assert(Rt:YaB t top ix).
{ refine(YeMT s t hp top ix Ready(proj1 Grow)Dom Byte _).
intros b len a Seg In;apply Older;pose proof(Ydw s hp ix b len Ready Seg);unfold YD in*;lia. }
refine(YeZO s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as<-.
assert(Pieces:forall b n0,YeW s hp dir parts records zones b n0 ->forall a,YD b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(Yon s hp dir parts records zones Dir b n0 Piece);unfold YD in*;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply Y7t|split]].
*exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Top(proj1 Grow)(or_introl eq_refl)Accounts Pieces).
*split.
-- intros b n0 a((q&length&Known&Lower&Upper) &Far)In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir)))q length Known);unfold YD in*;lia.
-- split;[exact Registered|split].
++intros b len Piece;left;exact(proj2(proj2(Yon s hp dir parts records zones Dir b len(YxF s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(Yba t top top r ix(YaQ _ _ _ R)(YaQ _ _ _ Rt));congruence).
subst r;left;exact(proj2(Ydw s hp ix b len Ready Seg)).
Qed.
End Qb5x.
Module Q9X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby Qag ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab Qat QQy QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QBm QTo Qb05 QaQ Qjj Qag QnT.
Local Opaque Yi guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:YxU):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:Yh guestFn_rollback_child_access=Seq(YQd 168 264)(Seq(YQd 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition YeuT f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qag.entry_ok k YeuT)(functions guestAst) &&Qag.keeps_key k YeuT(Yh guestFn_rollback_child_access)) [journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
    End Q9X.
Module Qb5y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9y QBm QyS Qas Qap QcK QT QN QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qby Qab.
Import Q9X.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End Reuse.
End Qb5y.
Module Qb5z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9y QBm QyS QaE Qas Qap QcK QT QN QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End Footprints.
End Qb5z.
Module Qb60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q9y QBm QyS QaE Qas Qap QcK QT QN QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qby Qab.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End Footprints.
End Qb60.
Module Qb61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QBm QSu Q2V QRp QyS QaG QU QN QT QJ ProtectedGlobal QcK Qas Qab Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5y Q9X QTo QaQ Qjj Q1b Q5Y Qbv Q9y Qb5z Qb60 QCR QQW Qam.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:= |matched_access_case child rv:Ya s(strlit "child")child ->YKQ(memory s)child 168 264 ->YKQ(memory s)child 176 272 ->handled_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)) |empty_merge_case ev rv:YF s ev ->YH ev ->YeuH s ev ->handled_child_return s(Yh guestFn_incorporate_child_on_success)(Some(panSem.Return rv)) |clear_retdata_case ev rv:YF s ev ->YH ev ->Ya s(strlit "n")(n2w 0) ->handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)) |grow_retdata_case ev len cap rv:YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->handled_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)).
Import SiteTracker.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Let footprint(s:state 64 F):=YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:= |simple_child_case p r:handled_child_return s p r ->placed_child_return s p r|reuse_retdata_case ev len cap dst rv:YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 -> (forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->placed_child_return s(Yh guestFn_set_retdata)(Some(panSem.Return rv)) |truncate_child_case child rv:Ya s(strlit "child")child -> (exists bytes nodes order cap,let tab:=load_table(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\ YiR(footprint s)(Ycyx tab nodes order cap)) -> (forall u,evaluate(YQd 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=load_table(memory u)child 176 in @journal_region F tab bytes nodes order cap(memory u) /\YiR(footprint s)(Ycyx tab nodes order cap)) ->placed_child_return s(Yh guestFn_rollback_child_access)(Some(panSem.Return rv)).
End Finish.
End Qb61.
Module Qb62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QBm QSu Qb5o QcK Qab QT QN QJ Qas Qb61 Q9y Q2V FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
End ChildArm.
End Qb62.
Module Qb63.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG QaF FrameIterationWork Qap Qct Qby QaD Qab.
Import QJ.
Open Scope N_scope.
Import Qfx Qfa.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas QyS QeG.
Import ProtectedGlobal.
Import Qb5r QBm Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
Definition YeuU {F}(s:state 64 F):Prop:=exists op ev rec,eval s Yar=Some(ValWord op) /\YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Ya9 s ev rec/\ ((exists fuel,Yyl YcN fuel op=true) \/95<=w2n op<=127).
Import Qb62.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
End DriverRollback.
End Qb63.
Module QsB.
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
Import QJ Qab QT QN QU Qgk.
Open Scope N_scope.
Import Parameters.
Import QaZ FrameIterationWork QM9 Qgl QKF Qdz QfD Qlx.
Local Opaque Yi guestAst evaluate.
    Theorem YeuV {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->exists ep,reached Ybo mid epilogue_call mid/\evaluate(epilogue_call,mid)=(None,ep) /\ ((Ya fin(strlit "go")(n2w 0) /\evaluate(YoO,ep)=(None,fin)) \/ (eval ep Yl5=Some(ValWord(n2w 0)) /\reached Ybo mid Ygx ep/\evaluate(Ygx,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If YzP YIp panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya5 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Rest)as(ep&Epi&Branch).
assert(Phase:reached Ybo mid YIp mid).
{ change(reached(If YzP YIp panLang.Skip)mid YIp mid).
eapply reached_child;[apply reached_root|exact(branch_run YzP YIp panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybo mid(Seq epilogue_call YWR)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached Ybo mid YWR ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold YWR in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep Yl5)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(YbMy ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run Yl5 YoO Ygx ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End QsB.
Module Qb64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QBm QSu Qb5o QcK Qab QT QN QJ Qas Qb61 Q9y Q2V FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb62.
Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
  End ChildArmRoot.
End Qb64.
Module Qb65.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG QaF FrameIterationWork Qap QQ Qct Qae Qby Qab.
Import QJ.
Open Scope N_scope.
Import QMy Qfx Qfa Qbo.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE QnT Qas QlK Qa4 QeG.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:forallb(fun k=>forallb(preserves_key k 7)Y5d)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import QarZ Q1t ProtectedGlobal.
Import Qb5m Qb5n QzU Qb51.
  Theorem YeuW {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(Yes4 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=Ya2 s op).
intros z r Exec Good.
pose proof(Yetj en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold Yyl in Static;destruct(Ygr op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Exec.
assert(Flow:YaX r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction).
destruct(Yt0 p en z ev rec fuel r Static M Fr(YiU s en ev rec eq_refl Stack)Exec Flow)as(S&K&W);split;[|exact S].
apply(Yes3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After en z p r(YYT s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Exec); [|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.
Theorem YeuX {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
apply(Yes4 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=Ya2 s(n2w b)).
intros z r Exec Good.
destruct(Ye1f b en z ev rec hp r Range eq_refl M Fr(YiU s en ev rec eq_refl Stack)H Max Exec Good)as(S&Keys&Words).
split;[|exact S].
pose proof(YbuF b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(Ygr _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(Yl2 _ _ _ R en eq_refl)as(_&Same&_).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(YbU key(preserves_key key 8)(YbM key 8) (Q1t.push_leaf b)_ en z r(proj1 M)Exec).
cbn[Q1t.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(Yes2 s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qb65.
Module Qb66.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qby QaD Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas QyS QeG.
Import ProtectedGlobal.
Import Qb5r QBm Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
Import panLang.
Import QT QN Qgk QaH QJ Qa3 QaP Qab QaD.
Import Qap FrameIterationWork Qbc.
Import Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab Qkz Qb63 Qb64 Qb62.
Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End DriverRollbackReturn.
End Qb66.
Module FlooredDriverReturn.
Import QaV Qbc Qxi Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb4 QcG Q6P QaF FrameIterationWork Qap QQ Qct QtD Q9V Q9W QQ7 Qx8 Q97 Qad Qae Qby QY Qaq QaD QZ Qab.
Import Qb4w Qb4y QG QJ Qac QaR QkS QaJ Qb5.
Open Scope N_scope.
Import Qb4z QMy Qfx Qgu Qfa Qaa Qbo Qaj.
Import RegisteredStackPhrase Qao Qay QFX QgH QadU QdT QaF QcO QBF.
Import Qag.
Import Ast.
Import QN QT Qh6.
Local Opaque evaluate Yi dispatcher guestAst.
Import QSp Q7U QaE QnT Qgu Qnh Qas Qdu QyS QlK Qa4 QbK QcO QeG QZ QU Qaf.
Import Qb5m QarZ Q1t ProtectedGlobal.
Import Qb5n Qb5r Qb5p QBm Qb5o Qb5q Qgl Qdz QazL Qbp Qa3 QaP QbS QaH FrameIterationWork QfQ.
Import panLang.
Import QG QT QN QQ QbQ QZ Qgk Qez QtA QaG Qck QaH QJ Qaf QY Qkd Qa3 Qb7 Qao Qay QaP Qch Qbr Qsh QLp Qab QaB QaA Qak QU QaD.
Import Qr0 QaF QlK Qfx Qap Qaa Qac Qt4 QbS FrameIterationWork QkJ QaC QNa Qaj Qbc Qfa.
Import Qct QtD Q9V Q9W Qad Qae Qgu QQ7 Qx8 Q97 QFI QVB Qam QZL Qvx Qb4h Qb4i Qf4 Qb4t Qb4s QmE Qw4 QDb Qadi Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU QAh QaN QbH.
Import asm.
Import Qtb Qex QPR Qci QPP QG QuI QBE QQh Qow Qaq Quj QlD QQc QZ Q8G QbX Qak Qcs Qam.
Import QcO QdP FrameIterationWork QbS QeG Qa3 QpC Qbs QY.
Import Qay QrF Qa9B Qab QaF Qao QgE Qaj QM9 Qwl Qgl Qkz QaI Qcu Qag QaA QfD QaZ QbC Qbg Qdz QaC Qm2 Qb63 Qb64 Qlx QNa Qb4 QKF Qb62 QsB Qb5q Qb5m Qb5n QzU Qb51 Qk2 QJV Qqp Qlc Qav Qfd Qcw QaS QMl QbB QcI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ QsR Qap.
Import Qaa QZ QaG Qmn QeG QaH QaF FrameIterationWork QJ Qab QnO QaD.
Import Qdw Qby QQ Qag ProtectedGlobal Qae Qad QY Qdu Qpu QgH QbQ.
Import Qh6 Qao Qay Qam Qfh Qmy QaV Qnw QnV QdT Qka Qfx Qgu Qak QbK Qaq Qbk Qba Qac Qir QfR Qaf.
Import Qfa Qnh Qbo Qaj Qm7 Qob Qes QlK Qbf Qmp Qvw PlacedSites.
Import Qye Qv5 QwH Qhi QuH QcS Qa7 Qc9 Qbr Qyd RunInvCont QwF.
Import Qf2 QrZ SiteEm QwO QwQ QwV Qyk Qi9 Qjy.
Import Qwy Qxa Qq3 Qwj Qw0 QwI QiZ QmR QnH Qqa Qeh Qw1.
Import Qs9 HandlerFam3 QwR CoreSites2 QwE QwY Qrv Qvt Qs1 QpM CoreSites3.
Import Qvq Qhm Qbe Qg0 Qw8 Qar Qax Qbt QwN Qc0 QbN SiteTracker.
Import QwZ Qtc Qss Qwx Qkr QvR QkO Qwf Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY Qxj Qqf Qa1 QaB QeS Qwu QoD QCQ QCV QsK QJI QFA QbU QJF Qeq Qdc QbH QG QdD Qce Qe3 QL5 QHk QLM QLX QBu Qd7 QL1 QMk QDH QCr QDJ QhA Qdt QFp QfV QgG Qb9 Qki QIE QHp QHN QH5 QC8 Qzx Qbg QvQ QzT Qgi Qan QaW Qah QaI QcT Qa6 QAl Qbs QwG Qyy QbP QcB QdW Qkl Qef Qu5 Qel QwC QgK QD0 QnL Qc1 QHS Qfm QJb Qai QvK Ql1 QgV QdR Qg8 QIX Qow QbG QIg Qgj Qgh QbW QiB QaJ Qhk QCa QBH QHW QdC Qn3 QLO QJZ QLT Qwl QaA QxU QDB QHL Qjp QIR QI7 QLE QbX QeM QdS QfQ QcL Qxr QtK QaN Qc8 Qt7 Qma Qhw Qch Qnq Qea Qcu QEM QAH QCU Qx4 QC9 QIy Qrr Qwg QwL QEg QJx QId QJM Qg5 QIQ Qco QAd.
Import QEV QBf QJz QKT Qke QK7 LowCells QLh QLi QKU QKY Qj1.
Import Qbv QKu QLz QKj Qkf QER QLJ Qaw Qdy Qfr QMc QL6 QLx QLq Qqs QqE QB4 QMj QMi Qc4 QfS QbO Qcx Qc2 Qas Qaz QfK Qbj Qfv Qli QaU Qic QLA QJN Qc7 Qx6 QeX QiL Qcd Qbd Qbz QvW Qu4 QEK QFD QxE Qu2 QIp QJR Qe2 Qxc Qw5 QeH QeB QdO Qkv Qgq QEC QeO QHD Qkt QyJ QGw Qrq QbE Qau QkW Qa0 Qbm QaT Qbi QGZ QAz QF9 Qat QaL QcH QMa Qh7 QgL QiT QiR QaM Qcv QhG Qbw Qdi QgW Qhy QaX Qa5 QcW Qfq Qcq QeZ Qei QfM Qde Qe7 Qdn Qdf QcN Qg1 QfE QgN Qhp Qep Qhz Qdh QeV Qi0 QhZ QiU QiG QhR Qi8 QhI Qja QiJ Qjd Qi3 QiS Qje Qi1 Qii Qis QfN Qhu Qjk Qjm QiY Qi6 Qjs Qjg Qjh QhL QgP Qjt Qjn QcY QiO QeI Qjw Qi7 QiW Qiz QiC Qbl QcA QeT QjD QbY Qi5 QhY QjW Qb8 QjH QeP QiE QjQ Qi2 QjT QjZ QjC QfU QgC QcM QjA Qd5 QdK Qe8 QgT Qgg Qfi QhJ QaE QbV QdY Qeg Qa9 QhM Qj8 QhP QhX Qdq QmK QhB Qci Qex QhW Qh9 QmA QiI QnM Qd4 QxQ QbC QMb Qr5 QLL QAo QgJ.
Import panProps.
Import words alignment.
Import QL8 QMD QMN QMB QNy QN3 QMU QNE QG1 QNG QN4 QNH QOg QnI QOq Qzu QNF QN2 QOa Qnk QNv QNu QN1 QjY QjJ Qg2 Qbq Qlr Qcc QMA Qet Qrw QkU Qc6 QfG Qfs QaC QoM Qf6 Qms Qqu Qk6 QqM Qjb Qrh QoO Qnm Qns QcV Qbn QjB Qer Qiv QqD QmU Qsc QqL QaO QgX QcQ QqX QaK Qud Qt6 QaZ Qdo Qdd Qrx Qoe Qjl QgM Qto Qtk Qrp Qur QuA Qvn QuC QuL QuG Qmh Qu8 Qtv Qo6 QgS QuD Qtf Ql0 Qp0 Qsw Qui QsV Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr QmQ Qmo QqN QnP Qn5 QuI QCF Quj Qk8 QAR QBW Qf7 Qa3 QCl QBG QCy QDk QDy QMG QMJ QCu QMS Qlt QML QNb QOb Qkm Qkd QNN QOo Qkz Qck QdP Qdk Qib QgE Qda QcZ Qpm Qa2 Qg6 Qiw Qre QsS Qs3 Qlg QdV Qo0 QmJ QgO Qu1 QtN QDt QtV QtT QuS QkI Qzr Qxu QAh Qfc QfX QyH Qvl QOK QOF QNV QDf QC4 QOh QOp Qta QNd QMO Qva QOi Qv3 Qmf QdA QCH Qsq Qtg QOL QuU.
Import Parameters SourceSemantics.
Import option.
Import QNO Qy9 QM6 Qca QMp QMg QLR QK9 QEw QL3 QxR Qs5 Qbb QKt QFW QFw QMf Qdb QCq QNM QeQ Qp8 QAY Qkn QGy QK6 QNs QNR QxB QA8 QBq QJv QMK Qfq QeI Qv3 Qa6 Qmf QuU QOM QkH QiF Qnj Qha Qn1 Qpb Qpc Qlo Qho Qdr QdQ QeE Qkb Qh1 QkG Qjz Qhg Qo9 QjR Qox Qph QfT QiP QmI Qok Qpi Qpj QoC QgU QhU Qek Qe6 Qp4 Qfg Qm8 Qiy QlW QoS QpY QnW QlV QnD QlA Qkk QrA Qth QqF Qpa QAp Qo8 QzI Qnl Qvz Qfn QE3 Qy7 QHZ QIi QIj QIt QHC QHR QON QwS QBK QcY QB2 QBy QA3 QyX QKx QOY.
Import QOG QuK Qsb Qvd Qqb QOr LinRel QIS QEO QIq QJJ LinDom.
Import QIW QK3 QOj QPd QFt QBR QMt Qta.
Import ZArith.
Import QBx Qf9 QzE QJ0 QJ1 QFE QKJ QLB QLY Qr8 QzX QG0.
Import QdF QvF QAe QEr QNz QMH RmdEffect ShaEffect.
Import QPe QOZ QNC QuU QwS QBK QcY Qzu QGu QKf QJW QtC QNx QOy Qu3 QFB Qzn QKk Qv2 Qv0 QJ4 QKl QN5 QMh QNT QJ7 QOz QNS QOA QKH QOR QMQ QzW QLP QOP QDd QOE QN7 QPf Qyx QDq QO6 QPg QNQ QPl QJf QPo QAS QPh.
Import Qy9 Qk2 QsK Qky Qc0 SiteTracker QeS Qke.
Import QdQ QtZ QwX QqT Qr4 QeE Qae QaL QpR Qd1 Qfg Qe6 QZ Qef Qu5 Qa4 Qav QbI Qeh.
Import Classical.
Import QJ Qaq QU QEi Qad Qax QaY Ql3 Qeu QbX Qkm Qe0 Qyx QeS Qc0 Qqb.
Import QcB Qtg QgF Qfe Qan Qwr Qfh Qkr Qse Qqf Qam Qhm Qbf QJk QPm Qbm QKZ QKm QD2 Qb2 Qbv Qap QpM Qav QbB QME QN Qba Qbz QaE QOB QEo QJy QOS QIJ QEW QaA QjU Qy6 Qxy Qbe QC5 Qx5.
Import QwW QFl Qmz FirstDirectRows QAS Qca QnC Qas Qhl.
Import QRT QN0 QRv SiteTracker QaC Qd0 QPy QPn QPK Qac QN9 QBA.
Import QJr Qab Qat QaD Qb3 Qc2 QbO Qbh QaR QcF QcU QQy QPc Qbj Qfn QaJ QlH QJO QLs QH6 QeA Qa6 Qag QEH QQ3 QBC QQ QaB QHq QRo QEE QMX QCK QsA QQ4.
Import Qbi QaL Qfu QlN QJ2 QPU QKw QuP.
Import QQ9 QSH QbE QS5 QTj QQq QPi QDL QNi QTz QNo QS0 QpN QRw QiN QsF QS1 QTA QLK Qaj QTc QqV Qsd Qm5 QaQ QT9 QeZ QaT Qde Qa0 Qy7 QUe QDW QO7 Qve QeR QjJ QCJ QRY QnT QTH QSp QTu QUx QUD QazM QM5 QKe QHX QGH Qyg Qdz QazL QUy QTn QSM QN8 Qks QLU QaxM QNc Qau Qx2 Qaa Qby QBm QyS Q7U Qb50 QzU Qb51 Qb65 Qb66 QsB.
Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:YS bs pl rows n bo arr tx log builder fence first log YP.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  Theorem YeuY root(start a b:state 64 F):mapped start ->reached root start Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->P a -> (forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->P ep ->evaluate(Ygx,ep)=(None,fin) ->P fin) -> (exists ep,mapped ep/\P ep/\evaluate(YoO,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(YeuV a b Done Run)as(ep&_&Epi&Br).
pose proof(Yes6 a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop&RootRun)|(_&ArmSite&Arm)];[left;exists ep;exact(conj(YI _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.
  Theorem YeuZ(s t:state 64 F)rv lower:mapped s ->P s -> (forall a b,reached driver s Yz a ->evaluate(Yz,a)=(None,b) -> ~YeuU a ->P a ->P b) -> (forall a ep fin,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->P ep ->evaluate(Ygx,ep)=(None,fin) ->P fin) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->P t \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj t=Yj fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj y=Yj fin).
assert(Lf:forall x y:state 64 F,Yj y=Yj x ->P x ->P y)by(intros x y E;exact(YYT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,Yj y=Yj x ->G x ->G y).
{ intros x y E[Px|(ep&fin&Me&Pe&Rr&Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(YdBC P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(YbN6 driver s x y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- destruct(YeuY driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))as[(ep&Me&Pe&Rr)|Pf].
+split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)(YbMy ep fin Rr))as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=Ybp(YaZ x)pc)in*.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(YeuU a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
+exact(YeuW a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo Before After La Check Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body).
+rewrite<-(n2w_w2n op)in Fetch.
exact(YeuX a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec(w2n op)lo Before After La Range Fetch(path_mapped _ _ _ _ M Site)Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.
Module Qb67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qaj Qab QT QN Qa9 Qat Qag QcK QC2 QfP QgH QA9 Qh6 Qch QbQ Qd8 QQ QaA QB7 Qck QaH Qap QJ QazW Qby QxH.
Local Opaque Yi guestAst evaluate.
  Definition Yeua(key:mlstring):bool:=forallb(Qag.entry_ok key YeZ0)(functions guestAst) &&Qag.keeps_key key YeZ0 YnY.
Example start_key_checks:Yeua journal_key=true/\Yeua(strlit "journal")=true/\ Yeua(strlit "journal_cap")=true/\Yeua(strlit "bs")=true/\Yeua(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yeub {F}(s t:state 64 F)child rec ret key:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yer child ->YkC s child ->Yeua key=true ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold Yeua in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8x s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall k,Qag.keeps_key k YeZ0 YnY=true ->forallb(Qag.entry_ok k YeZ0)(functions guestAst)=true ->FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(Yao _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb&Cb).
destruct(YLE before last rec ret Cb Tail)as(Gl&_).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem Yeuc {F}(x y:state 64 F)child rec key:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yer child ->empty_word x ->YkC x child ->Yeua key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),YapY in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(Yeub en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End Qb67.
Module Qb68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QEC QaT Qas Qab QQ QN QT QJ Qa9 Qat Qap Qb5l Qb5j QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Import Qab QT QN Qa9 Qat QcK Qch QbQ Qd8 QQ Qck QaH Qap QJ Q9w Qby.
Local Opaque Yi guestAst evaluate.
Import Qb5j QcK Qd8 Qk2 Qlc QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal QbQ.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK Qch QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QNN QOo Qkz Qck Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qk2 Qke Qef.
Import QJ QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab Qat QaD QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qby Q80 Qb67 Qb5l Q9w Qb5j.
  Lemma Yeud {F}(x:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:Ydg x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->YHc x tx log address ->exists hp old fresh warm,Yeta x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z&J&C) &AF&LF&_&Slot&Leaf&Roots).
exact(Yetf x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia)Z J C Slot Leaf(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp)end)).
Qed.
  Lemma Yeue {F}(x y head:state 64 F)child rec tx log address:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yer child ->empty_word x ->YkC x child ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->YHc x tx log address ->YHc head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj&Cl&Cc&_&_).
pose proof(YedF x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm&_&_&Dom&_).
assert(Sy:YHc y tx log address).
{ apply(Yeti x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(Yeuc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(Yeuc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(Yeuc x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(Yeti y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal(@globals 64 F)Fr)).
- exact(f_equal(@memaddrs 64 F)Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Fr)).
Qed.
End Qb68.
Module Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD.
Import QaF Qap FrameIterationWork.
Import Parameters.
Import QzU Q80 FlooredDriverReturn Qb65 Qb63 Qlx QaE Qb50 Qb68 Qdw Q6W Qas.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Yh2(x:state 64 F):=Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition Yeuf(x:state 64 F):=Yh2 x \/exists ep fin,mapped ep/\Yh2 ep/\evaluate(YoO,ep)=(None,fin) /\Yj x=Yj fin.
Lemma YzM(x y:state 64 F):Yj y=Yj x ->Yh2 x ->Yh2 y.
Proof. exact(YYT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma Yeug(x y:state 64 F):Yj y=Yj x ->Yeuf x ->Yeuf y.
Proof.
intros E[L|(ep&fin&M&P&Run&Same)];[left;exact(YzM x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma Yeuh(head:state 64 F)owns:YaV head bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->sourceBase<=w2n bs ->YHc head tx log address ->Yh2 head.
Proof.
intros T Cover Low Seed.
pose proof(YC8 head bs tx msg fence first owns _ Cover T)as Tables.
destruct(Yeud head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low(N.le_refl _)Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
exists nil;split;[|apply Yerx].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma Yeui(a out:state 64 F):mapped a ->evaluate(Yz,a)=(None,out) ->Yh2 a -> (~YeuU a ->Yh2 out) ->Yh2 out.
Proof.
intros M Body La Other.
destruct(classic(YeuU a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op&ev&rec&Fetch&Fr&Small&EndR&Stack& [(fuel&Check)|Range]).
- exact(YeuW a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite<-(n2w_w2n op)in Fetch.
exact(YeuX a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec(w2n op)lo Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.
End BeaconLive.
End Qno.
Module Qb69.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb4 QcG QaF FrameIterationWork Qap QQ Qx8 Qae Qby Qab.
Import QJ QaR.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas QeG.
Import Qb56 Qno Qb51 QFI Qb63.
Theorem Yeuj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Y7 s bs tx msg fence first owns ->Ycs s ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo s -> (~YeuU s -> ~YerW op ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo t) ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call(hp&os&fs&ws&H&A&Max&_) (ev&rec&Fr&Small&Gap&Stack)Live Other.
apply(Yeui bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(YerW op))as[Price|No];[|exact(Other Miss No)].
assert(Check:YVs(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(YVs(n2w(w2n op))=true);apply YesI.
destruct Tail as[Swap|[Data|[([|] &E)|([|] &E)]]];unfold YHN,YNP in*;lia. }
destruct(YH0 s t ev rec hp op(or_introl Price)Fetch M Fr Small Gap Stack H Max Call)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
pose proof(YVB s t(w2w op)M Fetch Check Call)as J.
apply(Yes2 s t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live); [|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qb69.
Module Qb6A.
Import QaG Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb4 QcG QaF FrameIterationWork Qap QQ Qct Qby Qab.
Import QJ QaR.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas Qa4 QeG.
Import Qb56 Qno Qb51 Qb63.
Import Qf4 Qb4r QQR QZL Qb4h Qb4i Qb69.
  Lemma Yeuk f cost:Ytk f=Some cost ->forallb(fun k=>preserves_key k 7 f)Qb56.rollback_counter_keys=true.
Proof.
unfold Ytk;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.
Theorem Yeul {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->Y7 s bs tx msg fence first owns ->Ycs s ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo s -> (~YeuU s -> ~Ye6 s op ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo t) ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(Yeuj s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(Ye6 s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev&rec&Fr&Low&Gap&St).
apply(Yes4 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Before After s t(w2w op)ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other&Active&Short)].
- assert(Same:Yj z=Yj s).
{ destruct Check as[(Pop&Zero)|(Byte&owner&message&flag&Static)].
- exact(Yer5(Ya2 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(Yeqx(w2n op)(Ya2 s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)). }
split;[exact(YzM bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(Ya9(Yj z)ev rec);now rewrite Same.
- unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
set(en:=Ya2 s(w2w op))in*.
set(Q:=fun x:state 64 F=>YTD s x ev rec/\ forall k,List.In k Qb56.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(YerP ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Run Good).
- intros x y E(C&K);split;[exact(Ye1r s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&K)Entry Body End;split.
+exact(YerQ s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+intros k In;destruct Entry as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbM k 7 f(proj1(forallb_forall _ _)(Yeuk f cost Price)k In)vs p ls rt L(set_locals ls(dec_clock x))y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack&Keys&Words) &Journal);split;[|exact Stack].
apply(Yes3 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Before After en z dispatcher r(YzM bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live)Run); [|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qb6A.
Module Qb6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qaf Qkd Qa3 FrameIterationWork Qb7 Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap Qac Qt4 QbS FrameIterationWork QaC.
Import Parameters.
Import Qct QtD Qad Qae Qb4 Qbp.
Definition Yeum {F}(s a b:state 64 F):=exists pre,driver_prefix s pre/\Yam Yap pre=true/\Yj a=Yj(dec_clock pre) /\ clock b<=clock pre/\ clock a<=clock pre.
Theorem Yeun {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower: (forall x y:state 64 F,Yj y=Yj x ->Live x ->Live y) -> (forall x y:state 64 F,Yj y=Yj x ->Result x ->Result y) ->Live s ->Result s -> (forall x y j,(exists pre,driver_prefix s pre/\Yam Yap pre=true/\x=dec_clock pre) ->reached driver s YR x ->evaluate(YR,x)=(None,y) ->source_work YA YR x=Some j ->lower<=clock y ->Live x ->Result y/\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(Yaz YA driver s)as(k&W).
destruct(Yai4 s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s Yce u ->Result u ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl)))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yaxn s));[exact(Rf s(Ydf s)eq_refl R0)|intros _;exact(Lf s(Ydf s)eq_refl L0)].
Qed.
  Theorem Yeuo {F}(s t:state 64 F)rv lower(G P R:state 64 F->Prop):let L:=fun u=>(G u/\Ycs u) /\P u in(forall x y,Yj y=Yj x ->P x ->P y) -> (forall x y,Yj y=Yj x ->R x ->R y) ->(forall x,P x ->R x) ->mapped s ->L s ->(forall x y,Yj y=Yj x ->G x ->G y) -> (forall x,G x ->exists hp,Yn x hp/\w2n hp<=w2n Yy) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yeum s a b ->L a ->(G b/\R b) /\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->P b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t/\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y)by(intros x y E(A&B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,Yj y=Yj x ->L x ->L y).
{ intros x y E((A&ev&rec&Fr&Low&Gap&Stack) &B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y)ev rec);now rewrite E]]]]. }
apply(Yeun L(fun x=>G x/\R x)s t rv lower Lf EndFrame Start(conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j(pre&Prefix&On0& ->)At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YbN6 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time(ex_intro _ pre(conj Prefix(conj On0(conj Frame(conj(N.le_trans _ _ _ ClockBound(N.le_sub_l _ _))MidClock))))) (Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Next:L out).
{ destruct(classic(Ye6 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga&ev&rec&Fr&Low&Gap&St) &_). destruct(Heap a Ga)as(hp&H&Max).
assert(Lift:Ya9 out ev rec/\(forall k,List.In k Yjt ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YH0 a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S&K&W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qb6B.
Module Qb6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdz QfD QM9 Qgl Qm2 Qlx QaZ FrameIterationWork QU Qby Qas ProtectedGlobal Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yeup {F}(mid fin:state 64 F):Ya mid(strlit "done")(n2w 1) -> (forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid) ->eval mid Yl5=Some(ValWord(n2w 1)) ->evaluate(Ybo,mid)=(None,fin) ->exists ep,Yj ep=Yj mid/\evaluate(YoO,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If YzP YIp panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid YzP=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(Ya5 _ _ _ _ Finish)as(z&Skip&Rest);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Rest)as(ep&Epi&Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep Yl5=Some(ValWord(n2w 1)))by(change(eval(Yj ep)Yl5=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold YWR in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qb6C.
Module Qb6D.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qby QDS Qdw QaD Qacp Qas Qb5 QQ.
Open Scope N_scope.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S.
  Theorem Yeuq {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index IndexS.
split.
- exact(YJ2 s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Yet6 s t hp top bs pl rows n bo arr tx log buf cell directory floor ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qb6D.
Module Qb6E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD Qdw Qhl Qacp Qat QdY QcC Qc2 QbO Qa0 Qbi Qbm QaT Qas Qaz QZ QU QN QT QJ QQ Qae QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qavb Qb5J Qb5K Qb5Q Qb5R Qb5S.
  Theorem Yeur {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yeq s hp owns(old++fresh))by(eapply Ycxz;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->Yeq s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yau owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Yrs s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd3j s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd3j s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(Yesu s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
End Qb6E.
Module Qb6F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qavb Qas QaD Qdw Qat QeO Qrz QbE Qa0 QaT Qbm Qaz QZ QU Qab QN QT QJ QQ QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLG Qb5J Qb5Q Qb5R Qb5S Qb6E.
  Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Definition query_owned(addr:word 64):=w2n addr+20<=dimword 64/\forall a,YcI addr 20 a ->exists b len,owns b len/\YD b len a.
Definition YWP ceiling(s:state 64 F):=YaV s bs tx msg fence first owns/\ Ypw s bs pl rows count bo arr tx log buf cell directory floor ceiling.
Lemma Yeus ceiling(s t:state 64 F):Yj t=Yj s ->YWP ceiling s ->YWP ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaV(Yj t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(Yest s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.
Theorem Yeut ceiling(s t:state 64 F)addr:mapped s ->YWP ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YWP ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(Yeus ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yeur ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yo item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yeus ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem Yeuu ceiling(s t:state 64 F)addr ret:mapped s ->YWP ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YWP ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(Yeus ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yeur ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaL(Yo item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yeus ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qb6F.
Module Qb6G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qld QeB QdO Qb5 QTm QcC Qdw QaD Qas Qat QdY Qa9 Qau Qae QbE QaT QJ QQ.
Open Scope N_scope.
Import Qb5E Qb5F Qb5J Qb5Q Qb5R Qb5S.
  Theorem Yeuv {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(packet protected:word64) (size bytes:N): (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Ptr Top Domain Byte DirectoryName IndexName IndexNameS Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yn in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:Yeq s hp owns(os++fs)).
{ apply(Ycxz s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(Yrs s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(Yh1 _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:Ypp s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:Ypp s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(YeAI s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1(proj1 Reads)b len D).
apply Keep;[lia|left;lia]. }
destruct(proj1 Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
destruct(proj1(proj2 Ix)hp old fresh Ptr Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(IndexReady:YaB t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2(proj1 Reads)item Index Ready b len S).
apply Keep;[lia|left;lia]. }
assert(SIndexReady:YaB t hp sitem).
{ pose proof SReady as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp hp _ _ _(table_lanes sitem)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads sitem SIndex SReady b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(YqC s t hp hp directory parts parts records zones Dir M Domain Byte Top(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros top post fresh' H' B' T' G'..|].
3:{ exact(Yesc s t item sitem hp hp hp hp(proj2(proj2 Ix))Index Ready SIndex SReady IndexName IndexNameS IndexReady SIndexReady). }
all:unfold Yn in H';unfold Yn in Top;rewrite Top in H';injection H' as<-;destruct(Yrs t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite IndexNameS|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(Yesn s t hp hp directory parts parts records zones(w2n fence)item sitem Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex IndexNameS SReady SIndexReady).
Qed.
End Qb6G.
Module Qb6H.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qby Qdw QaD Qas Qb5 QQ.
Open Scope N_scope.
Import Qb5J Qb6D Qb6G.
Theorem Yeuw {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(Yeuq s t hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first(w2n fence)owns).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QdO Qb5 Qdw QaD Qas Qat Qa9 Qae QaT QJ QQ.
Open Scope N_scope.
Import Qb5J Qb6D Qb6G.
Theorem Yeux {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Storage Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(Yeuv s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index Storage ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End Qb6H.
Module Qb6I.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Qbh QaR QBX QaJ Qbi QaL QZ Qa9 Qat Qae Qld QoW Qb5 QQ.
Open Scope N_scope.
Section Preservation.
Context {F}(s t:state 64 F)(Mem:memory t=memory s)(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Lemma Yeuy base specs rows:List.Forall2(YaU s base)specs rows ->List.Forall2(YaU t base)specs rows.
Proof.
intros R;induction R;constructor;[|assumption].
unfold YaU,Yan,Yl in*;now rewrite Dom,Mem.
Qed.
Lemma Yeuz hp r:YaB s hp r ->YaB t hp r.
Proof.
intros(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
Lemma Yev0 hp owns rows:Ydn s hp owns rows ->Ydn t hp owns rows.
Proof.
intro Rows;apply(YlZ s t hp hp owns rows Rows(N.le_refl _)Dom Byte);intros;now rewrite Mem.
Qed.
Theorem Yev1 bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s -> (forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Y7 s bs tx msg fence first owns ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Y7 t bs tx msg fence first owns/\YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M Keys(h&os&fs&ws&H&A&Max&Bs&TxBound&Fence&Msg&Top&B&T&O&R&W&Group0&Unique&Bounds) (hp&parts&records&zones&old&fresh&index&Ptr&Dir&Block&Tx&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SI&Floor&Bound&Regions&Reads).
assert(PtrKeep:forall p,Yn s p ->Yn t p).
{ intros p P;unfold Yn;rewrite Keys;[exact P|cbn;auto]. }
assert(Index:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;right;right;right;right;left;reflexivity).
split.
- exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yeuy;assumption|apply Yev0;assumption|rewrite Keys;[assumption|cbn;auto]].
- exists hp,parts,records,zones,old,fresh,index;do 17(split;[shelve|]). Unshelve. all:try assumption.
all:try solve[apply PtrKeep;assumption|apply Yeuy;assumption|apply Yev0;assumption|apply Yeuz;assumption|rewrite Index;assumption].
+refine(YeDn s t hp hp dir parts parts records zones ceiling index Dir Reads _ Name Index Ready(Yeuz _ _ Ready)).
intros;now rewrite Mem.
+refine(YqC s t hp hp dir parts parts records zones Dir M Dom Byte(PtrKeep hp Ptr)(N.le_refl _)(or_introl eq_refl)_ _).
*apply Keys;right;right;right;left;reflexivity.
*intros;now rewrite Mem.
+intros r I Case;apply Yeuz,Strong;[exact I|].
unfold Yl in Case|- *;now rewrite Mem in Case.
Qed.
End Preservation.
End Qb6I.
Module Qb6J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdz QfD Qm2 Qlx FrameIterationWork QU Qby Qas Qb5 ProtectedGlobal Qag Qab QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb6C Qb6I QaR QBX.
Theorem Yev2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s ->Y7 s bs tx msg fence first owns ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Ya s(strlit "done")(n2w 1) -> (forall ep,evaluate(Qdz.epilogue_call,s)=(None,ep) ->Yj ep=Yj s) ->eval s Yl5=Some(ValWord(n2w 1)) ->evaluate(Ybo,s)=(None,t) ->Y7 t bs tx msg fence first owns/\YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling/\memory t=memory s.
Proof.
intros M Tables Cat Done Epi Kind Run.
destruct(Yeup s t Done Epi Kind Run)as(ep&Frame&Finish).
assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite Frame).
assert(Mem:memory t=memory s)by(exact(eq_trans(YO6 _ _ Finish)(f_equal(@memory 64 F)Frame))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Frame:FLOOKUP(globals ep)k=FLOOKUP(globals s)k).
refine(Yao k(fun _=>false)_(YoO,ep)(proj1 Me)K _ _ Finish).
apply forallb_forall;intros item _;reflexivity. }
assert(Names:forall k,List.In k[strlit "heap_ptr";strlit "ts";strlit "bs";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply Keys;reflexivity. }
destruct(Yev1 s t Mem Dom Byte bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns M Names Tables Cat)as(T&C).
exact(conj T(conj C Mem)).
Qed.
End Qb6J.
Module QoP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qas Qgk QfF QaH Qab QN QT QJ Qaw2 QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawA QawB Qap QawC QfA Qr5 QawH.
Import Qawj Qawk FrameIterationWork.
Import QEH QfD Qam.
Definition Yev3 {F}(s:state 64 F):=eval s Yl5=Some(ValWord(n2w 1)) /\(eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists saved,eval s(Ybc(strlit "cur_cont")24)=Some(ValWord saved) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord saved)).
End QoP.
Module Qb6K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaD Qby QQ ProtectedGlobal.
Import Qfx Qgu Qac Qfa Qbo Qaj QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import ProtectedGlobal.
Import Qb6F Qb5 Qas Qap.
Example stack_helpers_keep_storage_index:forallb(preserves_key(Yag true)7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yev4 {F} stmt(s t:state 64 F)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true).
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(Yag true)=FLOOKUP(globals s)(Yag true)).
assert(Frame:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ Prior;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(YvW stmt s P Frame _(Yqm stmt s P Frame YcN _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z At Prior Enter Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbM(Yag true)7 f((proj1(forallb_forall _ _))stack_helpers_keep_storage_index f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Prior).
Qed.
Section PairedStack.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YWP bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
End PairedStack.
End Qb6K.
Module Qb6L.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qaa QaK QaO QaZ QaB QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QaA QOl QlG QQ QN.
Definition Yev5(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset -> (forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Yev6 off e:off<72 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->Yev5(panLang.Store(Ycus off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ycus off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycus eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybr _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));exact(Room off Bound).
Qed.
Lemma Yev7 g p q:Yev5 p ->Yev5 q ->Yev5(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Yev8 p q:Yev5 p ->Yev5 q ->Yev5(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Lemma Yev9:Yev5 Ycux.
Proof.
apply Yev7;[apply Yev8|apply Yev7].
- apply(Yev6 56);[reflexivity|intros;eexists;reflexivity].
- apply(Yev6 64);[reflexivity|intros;eexists;eassumption].
- apply(Yev6 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma YevA {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off -> (forall i,i<72 ->a<>(bs+n2w i)%w) ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaG Ycux(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(Yev9 _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
Lemma YevB {F}(s t:state 64 F)bs target:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n target<w2n bs ->w2n bs+72<=dimword 64 ->evaluate(YpM,s)=(None,t) ->memory t target=memory s target.
Proof.
intros M B Low High Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
change(memory z target=memory s target);refine(proj2(YevA en z bs(n2w 1)target val B _ _ Body)).
- unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End Qb6L.
Module Qb6M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qaa QaM QaX.
Import extra.
Import ProtectedGlobal.
Import QaVK.
Import SourceSemantics.
Import Qhu QaQ.
Definition YevC(pl arr:word 64)(n:N)(a:word 64):Prop:=a=(pl+n2w 32)%w \/a=(pl+n2w 40)%w \/exists j,j<n/\(a=(arr+n2w(16*j))%w \/a=Ynm arr j).
Definition YevD(pl arr:word 64)(n:N) (m:YxU):heap_assertion.
Proof.
refine {|cells:=YevC pl arr n;holds:=fun h=>forall a,YevC pl arr n a ->h a=m a|}.
intros x y Same H a Cell;rewrite Same by exact Cell;exact(H a Cell).
Defined.
Lemma YevE pl arr(bs:word 64)n:w2n pl+136<=w2n bs ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n bs ->forall m,owned_below(YevD pl arr n m)bs.
Proof.
intros P A B m a[->|[->|(j&J& [->| ->])]];unfold Ynm;rewrite Yq;pose proof(w2n_lt bs);lia.
Qed.
Lemma YevF {F}(s t:state 64 F)pl arr n(bs:word 64):memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<1073741824 ->YMY s pl bs ->holds(YevD pl arr n(memory s))(memory t) ->memory t(pl+n2w 40)%w=Word(n2w n) /\YMY t pl bs.
Proof.
intros A N Bound(Room&rows&count&R&C&Small&After&Size&Values)Keep.
rewrite A in R;injection R as<-;rewrite N in C;injection C as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst count.
assert(Cells:forall a,YevC pl arr n a ->memory t a=memory s a)by exact Keep.
assert(T:memory t(pl+n2w 40)%w=Word(n2w n))by(rewrite Cells;[exact N|right;left;reflexivity]).
split;[exact T|split;[exact Room|exists arr,n]].
split;[rewrite Cells;[exact A|left;reflexivity]|split;[exact T|split;[exact Bound|split;[exact After|split;[exact Size|]]]]].
intros j J;destruct(Values j J)as(ptr&len&P&L&Range);exists ptr,len.
split;[rewrite Cells;[exact P|right;right;exists j;auto]|split;[rewrite Cells;[exact L|right;right;exists j;auto]|exact Range]].
Qed.
End Qb6M.
Module Qb6N.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QU QQ Qac QG QJ QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QnE QaQ QaS Qaa QaM QaX QU Qa4 Qac.
Import extra.
Import ProtectedGlobal.
Import Qai QaVK.
Import SourceSemantics.
Import Qai QCl Quj QaYF QaQ Qbw QjP Qei QlG Qb6L QdK Qc4.
Definition YevG:=[seq_second;seq_second;seq_second].
Example transaction_pointer_from_history:unique_route YevG(YLk[declaration_tail;declaration_tail]Yk8)Yhd YtN.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YevH {F}(start s t:state 64 F)pl bs n lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yhd s ->follows_route YevG Yhd s YtN t ->lower<=clock t ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n pl ->YaJ(w2n bs+72)(globals s) ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->memory s(pl+n2w 40)%w=Word(n2w n) ->YMY s pl bs ->Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\YMY t pl bs/\YaJ(w2n bs)(globals t).
Proof.
intros M B Prior Saved Visit Path Cut Block Front(hp&Ptr&Low&High)Pl Ntx Count Rows.
pose proof(YdD _ _ _ _ _ Path)as To.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&_& <-).
assert(S:evaluate(panLang.Skip,s)=(None,a))by(inversion E1;subst;assumption);rewrite evaluate_eqn in S;injection S as<-.
assert(Fresh:evaluate(Qc4.fresh_tx_call,s)=(None,b))by(inversion E2;subst;assumption).
assert(Anc:evaluate(YpM,b)=(None,c))by(inversion E3;subst;assumption).
assert(Hit:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|apply seq_left_run]).
destruct(Ys3 start s b lower M B Hit Prior Saved ltac:(pose proof(Yas _ _ _ _ To);lia)Fresh)as(base&Hp&Ts&Stable&_&_&Keep).
unfold Yn in Hp;rewrite Ptr in Hp;injection Hp as<-.
pose proof(YI _ _ _ _ Fresh(path_mapped _ _ _ _ M Visit))as Mb.
assert(Cells:forall a,w2n pl<=w2n a ->w2n a+8<=w2n bs ->memory c a=memory s a).
{ intros a A End;rewrite(YevB b c bs a Mb(eq_trans Stable Block)ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Anc).
apply Keep;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
assert(Loc:locals c=locals s).
{ destruct(YbP _ _ _ _ _ Anc Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->).
change(locals b=locals s);destruct(YbP _ _ _ _ _ Fresh Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity. }
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Cells;[exact Count|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia|rewrite Yq;pose proof(proj1 Rows);pose proof(w2n_lt bs);lia].
- split;[apply(Y2D s c pl bs bs Rows(N.le_refl _));exact Cells|].
destruct(YPJ start s b M B Hit Fresh)as(base&stop&_&_&Ts' &End&_&Fit&_).
rewrite Ts in Ts';injection Ts' as<-.
exists stop;split;[|lia].
destruct(YbP _ _ _ _ _ Anc Logic.I)as(vs&body&ls&rt&rv&mid&_&Look&Run&_& ->).
rewrite(proj1 Mb)in Look;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop)).
rewrite(Qa4.YbM(strlit "heap_ptr")3(strlit "track_ancestor_access")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);exact End.
Qed.
End Qb6N.
Module Qb6O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qae QN QT QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qad QaM QaX.
Import extra.
Import ProtectedGlobal.
Import Qai.
Import SourceSemantics.
Import Qai QCl Quj QaYF QaQ QgG Qd5 QdK.
Definition YevI(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "lasth") |Seq panLang.Skip(Seq(Call _ f _)(Seq(Call _ g _)_))=>bool_decide(f=strlit "state_fresh_tx") &&bool_decide(g=strlit "track_ancestor_access") |_=>false end.
Theorem YevJ {F}(start t:state 64 F)lower site:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (site=Yof \/site=Yhd) ->reached QG.entry_call start site t ->lower<=clock t ->exists bo hp,FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yn t hp/\w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros M B U P[->| ->]Site Cut;eapply(YdIy YevI _ start t lower);try eassumption;vm_compute;repeat split;reflexivity.
Qed.
End Qb6O.
Module Qb6P.
Import Qan QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QnE QbN QaQ QaS QaZ QaM Qaj Qdb QaX QU Qac.
Import extra.
Import Qag QnI ProtectedGlobal.
Import Qai Qah QaVK.
Import SourceSemantics.
Import Qai QCl Quj Qaw QaYF QaQ Qbw QdK QgP Qb6O QgG QdZ Qb6M Qyo Qd5 Qb8 Qe8 QfS.
Definition YevK {F}(s:state 64 F)pl bs n:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YaJ(w2n bs+72)(globals s) /\memory s(pl+n2w 40)%w=Word(n2w n) /\YMY s pl bs.
Definition YevL {F}(start:state 64 F)lower:=forall call(s t:state 64 F)pl bs n arr, (call=YjF \/call=Ygk) ->reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YG<=w2n pl ->Ybe start pl ->n<1073741824 ->YevK s pl bs n ->memory s(pl+n2w 32)%w=Word arr ->owned_below(YevD pl arr n(memory s))bs ->holds(YevD pl arr n(memory s))(memory t).
Local Lemma YevM {F}(start:state 64 F)lower call s t pl bs n:mapped start ->YevL start lower ->(call=YjF \/call=Ygk) ->reached QG.entry_call start call s ->evaluate(call,s)=(None,t) ->lower<=clock t ->Ya s(strlit "pl")pl ->Ya s(strlit "ntx")(n2w n) ->w2n YG<=w2n pl ->Ybe start pl ->n<1073741824 ->YevK s pl bs n ->YaJ(w2n bs+72)(globals t) ->YevK t pl bs n.
Proof.
intros M Calls Which At Run Cut Pl Ntx Low Nibble Bound R Fl;pose proof R as(Block&Floor&Count&Rows).
pose proof Rows as(Room&arr&cnt&A&C&Small&After&Size&Values).
rewrite Count in C;injection C as Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;subst cnt.
pose proof(Calls call s t pl bs n arr Which At Run Cut Pl Ntx Low Nibble Bound R A(YevE pl arr bs n Room After Size(memory s)))as Keep.
destruct(YevF s t pl arr n bs A Count Bound Rows Keep)as(Ct&Rt).
split;[|exact(conj Fl(conj Ct Rt))].
destruct Which as[->| ->];lazymatch type of Run with evaluate(?pc,s)=_=>rewrite(Yao _ _(proj1 QgP.block_pointer_after_init)(pc,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run);exact Block end.
Qed.
Definition YevN:=[seq_second;declaration_tail;seq_second;seq_second].
Example system_pair_route_checked:unique_route YevN(YLk[seq_second;seq_second;seq_second;declaration_tail;declaration_tail]Yk8)YaM Yhd.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YevO {F}(s:state 64 F)rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rest IH];intros lo H;[exact H|destruct H as(hi&_&Gap&_&T);specialize(IH hi T);lia]. Qed.
Theorem YevP input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start Yhd site ->YevL start lower ->exists pl bs n,Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\w2n YG<=w2n pl/\n<1073741824/\YevK site pl bs n.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof system_pair_route_checked as U.
destruct(YeX _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms;pose proof(YdD _ _ _ _ _ Path)as To.
destruct(Ymg input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ To);lia)Visit)as(pl&bs&bo&n&Block&Nibble&Front&Pl&Ntx&Count&Small&Bo&Before&Fit&Rows&lo&buf&stop&Lo&Stop&_&End&_&Tables).
pose proof(YevO s _ _ lo Tables)as Below.
assert(Layout:YevK s pl bs n)by(split;[exact Block|split;[exists stop;split;[exact Stop|lia]|exact(conj Count Rows)]]).
pose proof(YnB _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path)as PlT.
pose proof(YnB _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path)as NT.
destruct Path as(q&a& [= <-] &E1&q2&b& [= <-] &E2&q3&c& [= <-] &E3&q4&t& [= <-] &E4&_& <-).
assert(First:evaluate(YjF,s)=(None,a))by(inversion E1;subst;assumption).
assert(Last:evaluate(Ygk,c)=(None,t))by(inversion E4;subst;assumption).
assert(AtC:reached QG.entry_call start Yja c)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]|exact E3]).
assert(Rest:reached Yof a Yhd t)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E2]|exact E3]|exact E4]).
assert(Aroot:reached QG.entry_call start Yof a)by(eapply reached_child;[exact Visit|exact E1]).
assert(Acut:lower<=clock a)by(pose proof(Yas _ _ _ _ Rest);lia).
destruct(YevJ start a lower Yof M(Yaa _ _ _ D)Prior Saved(or_introl eq_refl)Aroot Acut)as(ba&ha&B1&H1&L1).
destruct(YevJ start t lower Yhd M(Yaa _ _ _ D)Prior Saved(or_intror eq_refl)Root Cut)as(bt&ht&B2&H2&L2).
assert(Ba0:FLOOKUP(globals a)(strlit "bo")=Some(ValWord bo)).
{ rewrite(Yao _ _(proj1 block_output_name_checked)(YjF,s)(proj1 Ms)eq_refl _ _ First);exact Bo. }
rewrite Ba0 in B1;injection B1 as<-.
rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)YaM _ _ _(proj1 Ms)eq_refl To)),Bo in B2;injection B2 as<-.
destruct(YevM start lower YjF s a pl bs n M Calls(or_introl eq_refl) (reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))First ltac:(pose proof(Yas _ _ _ _ Rest);lia)Pl Ntx Front Nibble Small Layout ltac:(exists ha;split;[exact H1|lia]))as(Ba&Fa&Ca&Ra).
assert(Test:evaluate(YCB,b)=(None,c))by(inversion E3;subst;assumption).
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit E1)E2))as Mb.
pose proof(YgH _ Yh3 _(proj2(proj2 history_prefix_shape))b c _(proj1 Mb)Test)as Same.
assert(Mem:memory c=memory a)by(inversion E2;subst;exact(f_equal fst Same)).
assert(G:globals c=globals a)by(inversion E2;subst;exact(f_equal snd Same)).
assert(Rc:YevK c pl bs n).
{ split;[rewrite G;exact Ba|split;[rewrite G;exact Fa|split;[rewrite Mem;exact Ca|]]].
apply(Y2D a c pl bs bs Ra(N.le_refl _));intros;rewrite Mem;reflexivity. }
assert(Loc:locals t=locals c)by(destruct(YbP _ _ _ _ _ Last Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,bs,n;split;[unfold Ya;rewrite PlT;exact Pl|split;[unfold Ya;rewrite NT;exact Ntx|split;[exact Front|split;[exact Small|]]]].
eapply(YevM start lower Ygk c t pl bs n M Calls(or_intror eq_refl));[eapply reached_child;[exact AtC|apply seq_left_run]|exact Last|exact Cut|unfold Ya;rewrite<-Loc,PlT;exact Pl|unfold Ya;rewrite<-Loc,NT;exact Ntx|exact Front|exact Nibble|exact Small|exact Rc|exists ht;split;[exact H2|lia]].
Qed.
End Qb6P.
Module QQG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaVK.
Import asm.
Import lemmas.
Import QaP QPM.
Definition YyQ {F}(s:state 64 F) :=exists arr n j pl(base:word 64),Ya s(strlit "ptxs")arr/\Ya s(strlit "i")(n2w j) /\j<n/\ YciR s arr n pl/\YZ s/\Yn s base/\w2n pl<=w2n base.
Definition YevQ {F}(s:state 64 F)arr n pl:=YciR s arr n pl/\exists hp,Yn s hp/\YZ s/\w2n pl<=w2n hp/\w2n arr+16*n<=w2n hp.
End QQG.
Module Qb6Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaTx Qda.
Import asm.
Import lemmas.
Import QaP QnE QPM QnG QaX.
Definition YevR:=Dec(strlit "ptxs")One(panLang.Load One(Op Add[loc "pl";panLang.Const(n2w 32)]))index_site.
Example transaction_pointer_path:unique_route[declaration_tail;declaration_tail]Yk8 YevR(Seq Yeb Yfs).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YevS {F} k sh e q(s u:state 64 F):child_run(Dec k sh e q)s q u ->exists v,eval s e=Some v/\u=set_var k v s.
Proof. intros H;inversion H;subst;eauto. Qed.
Theorem YevT {F}(start init:state 64 F):mapped start ->reached QG.entry_call start(Seq Yeb Yfs)init ->exists s,reached QG.entry_call start YevR s/\memory init=memory s/\globals init=globals s/\ FLOOKUP(locals init)(strlit "ntx")=FLOOKUP(locals s)(strlit "ntx") /\ forall pl arr,Ya s(strlit "pl")pl ->Yl s pl 32=Word arr ->Ya init(strlit "ptxs")arr.
Proof.
intros M R;destruct(YeX _ _ _ _ _ _ transaction_pointer_path(proj1 M)R)as(s&At&p&mid& [= <-] &First&q&last& [= <-] &Second&_& <-).
destruct(YevS _ _ _ _ s mid First)as(v&Read& ->).
destruct(YevS _ _ _ _ _ last Second)as(i&_& ->).
exists s;split;[exact At|split;[reflexivity|split;[reflexivity|split]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros pl arr P Cell.
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w)).
{ cbn[eval loc extra.OPT_MMAP];rewrite P;reflexivity. }
pose proof(Ycgf s _ _ _ _ Addr Cell Read)as ->.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb6Q.
Module Qb6R.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ QaM QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai QaVK.
Import SourceSemantics.
Import Qcc Qai QCl Quj QaYF QaQ QfS Qb6Q.
Definition YevU(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "ptxs")|_=>false end.
Local Lemma YevV {F}(start t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YevR t ->lower<=clock t ->YZ t.
Proof.
intros M B U P Visit Cut;eapply(Yld YevU start t YevR lower);try eassumption;try reflexivity.
Qed.
Definition YevW {F}(start:state 64 F)arr n pl:=exists t(bs:word 64),reached QG.entry_call start YevR t/\Ya t(strlit "pl")pl/\ Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 32)%w=Word arr/\n<1073741824/\ w2n YG<=w2n pl/\w2n pl+136<=w2n bs/\w2n arr+16*n<=w2n bs/\YMY t pl bs.
End Qb6R.
Module Qb6S.
Import QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QQ QG QJ QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QbN QaQ Qb9 Qep Qdd QaB QaXY Qiz QaM QaX QU Q71.
Import extra.
Import ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qb2D QaXY Qaf Qb29 Qgn.
Local Lemma YevX input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YAn t ->Ya t(strlit "si")si ->Yis start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeX _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YN _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
rewrite(YnB _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(YavD _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeX _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YKf,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbP _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(YeiF input ctxt s0 k v si D At S).
Qed.
Theorem YevY input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->Yis start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yjs en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YeiK input ctxt s0 k en lower D U P ltac:(pose proof(Yas _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&_&Gap&Obj&_).
destruct(ProofBatch0076.Qb2D.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeX _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(YevX input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(YgT _ _ _ V)as(w& ->);destruct(YMg en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
intros ws H;specialize(Digit ws H);lia.
Qed.
End Qb6S.
Module Qb6T.
Import QbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import Qdy QbN QaQ Qb9 QaM QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai.
Import SourceSemantics.
Import QdZ Qaf Qgn Qb6R Qb6Q Qc0 Qbw Qb2E Qb6S.
Fixpoint preserved_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>keeps_local key a&&preserved_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&preserved_slot_route key rest b|_,_=>false end.
Theorem YJo {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->preserved_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfE _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(YeO _(_,_)Safe);[eassumption|left;reflexivity].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4u;exact Safe.
+destruct(Ymq _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4u;exact Safe.
Qed.
Definition YevZ:=spine_route YevU Yaq.
Local Example pointer_after_output:unique_route YevZ YevU Yaq YevR/\preserved_slot_route(strlit "pl")YevZ Yaq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yeva input ctxt s0 k t pl lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YevR t ->lower<=clock t ->Ya t(strlit "pl")pl ->Yis start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeX _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
apply(YevY input ctxt s0 k lower out pl D U P R);[pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia|].
unfold Ya in Pl|-*;rewrite<- (YJo _ _ _ _ _ _ _ Origin Slot(YN _ _ C _ _ R)Path);exact Pl.
Qed.
Theorem Yevb input ctxt s0 k t pl lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YevR t ->lower<=clock t ->Ya t(strlit "pl")pl ->Ybe start pl.
Proof.
intros D start U P Hit Cut Pl;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct pointer_after_output as[Origin Slot];destruct(YeX _ _ _ _ _ _ Origin C Hit)as(out&R&Path).
destruct(YeiL input ctxt s0 k out lower D U P ltac:(pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia)R)as(p0&_&_&_&_&Nibble&_&Bind&_).
unfold Ya in Pl,Bind;rewrite(YJo _ _ _ _ _ _ _ Origin Slot(YN _ _ C _ _ R)Path),Bind in Pl;injection Pl as<-;exact Nibble.
Qed.
End Qb6T.
Module Qyp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qb8 QQ Qah QJ QN QT Qac Qab QU Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaI.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QXX Qb6S QaX Qb9 Qbw QPJ Qgn Qdy Qb6T.
Definition Yevc:=spine_route YK1 Yaq.
Example beacon_payload_route:unique_route Yevc YK1 Yaq YaM/\ preserved_slot_route(strlit "pl")Yevc Yaq=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Theorem YxD input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->Yis start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(YevY input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End Qyp.
Module Qb6U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qby Qas Qb5 ProtectedGlobal Qag Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qev Qag QaF FrameIterationWork QaH.
Local Example dispatch_keeps_storage_name:keeps_key(Yag true)Yht Yz=true.
Proof. vm_compute;reflexivity. Qed.
End Qb6U.
Module Qb6V.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qay QbM QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab QVB Qam.
Local Abbreviation pop_body:=(Yh guestFn_stack_pop).
Definition Yevd:=Eval vm_compute in match block_bound YA pop_body with Some n=>n|None=>0 end.
Example pop_work_limit_checked:block_bound YA pop_body=Some Yevd.
Proof. reflexivity. Qed.
  Lemma Yeve {F} p(s t:state 64 F)r k:Yd9J p=true ->code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(p,s)=(r,t) ->source_work YA p s=Some k ->k<=1+Yevd.
Proof.
intros Check C Empty Run W;unfold Yd9J in Check;destruct p;try discriminate Check.
lazymatch type of Run with evaluate(DecCall _ _ _ ?args _,_)=_=>destruct args end;try discriminate Check.
apply bool_decide_spec in Check;subst.
assert(Look:lookup_code Yi(strlit "stack_pop") (@nil(v 64))=Some(pop_body,(FEMPTY,Comb[One;One;One;One]))).
{ unfold lookup_code;assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(pop_body,Comb[One;One;One;One])))by(vm_compute;reflexivity);rewrite Fn.
match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;constructor);rewrite B end;reflexivity. }
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;cbn[extra.OPT_MMAP]in W;rewrite C,Look in W.
destruct(clock s=?0)eqn:Tick in W;[injection W as<-;change(1<=1+Yevd);apply N.le_add_r|].
set(en:=set_locals FEMPTY(dec_clock s))in*.
destruct(Ya4e _ _ _ pop_work_limit_checked en)as(j&J&Bnd);apply YaDM in J;rewrite J in W.
pose proof(Yd9I F en C Empty)as Reject.
destruct(evaluate(pop_body,en))as[[out|]z]eqn:E;destruct Reject as[Stop _];[destruct out|];try contradiction Stop;injection W as<-;change(1+(j+0)<=1+Yevd);lia.
Qed.
End Qb6V.
Module Qb6W.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc Qao Qay QbM QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qvx QaV Qab QVB Qam Qb4i Qak.
Local Opaque evaluate dispatcher Yi.
Definition Yevf(p:prog 64)(n:N):=forall F(s t:state 64 F)r k,code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(p,s)=(r,t) ->Yah r ->source_work YA p s=Some k ->k<=n.
Lemma Yevg f args tail ps b rt n:FLOOKUP Yi f=Some(ps,(b,rt)) ->Yd9H b ->Yevf b n ->let call:=panLang.Call(Some(None,None))f args in Yevf(Seq call tail)(1+YA call+n).
Proof.
intros Fn Reject Budget call F s t r k C Zero Run Good W.
rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn call)in Run,W;unfold call in Run,W;cbn[evaluate_body]in Run,W.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args;[|injection Run as<- <-;contradiction].
destruct(lookup_code(code s)f vs)as[[body[ls sh]]|]eqn:L;[|injection Run as<- <-;contradiction].
assert(Same:body=b)by(exact(Yal _ _ _ _ _ _ _ _ _ C Fn L));subst body.
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|].
rewrite fix_clock_evaluate in Run,W.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Reject F en C Zero)as No.
destruct(evaluate(b,en))as[[o|]u]eqn:B;[destruct o|];try solve[injection Run as<- <-;contradiction];try solve[exfalso;exact(proj1 No)].
injection Run as<- <-.
fold call in W;rewrite(YaO YA call)in W;unfold call in W;cbn[work_layer]in W.
unfold YgK in W;rewrite Args,L,Tick in W.
fold en in W;rewrite B in W.
destruct(Yaz YA b en)as(j&J);fold en in W;rewrite J in W.
pose proof(Budget F en u _ j C Zero B Good J)as Cap.
change(Some(1+(YA call+(j+0)))=Some k)in W;injection W as<-;change(1+(YA call+(j+0))<=1+YA call+n);lia.
Qed.
Lemma Yevh name sh e body n:Yevf body n ->Yevf(Dec name sh e body)(YA(Dec name sh e body)+n).
Proof.
intros Budget F s t r k C Zero Run Good W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[v|]eqn:E;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)in Run,W;[|injection Run as<- <-;contradiction].
rewrite<-YaO in W.
lazymatch type of Run with context[evaluate(body,?st)]=>set(en:=st)in*end.
destruct(evaluate(body,en))as[o u]eqn:B;injection Run as<- <-.
destruct(Yaz YA body en)as(j&J);rewrite J in W;injection W as<-.
apply N.add_le_mono_l;exact(Budget F en u o j C Zero B Good J).
Qed.
Lemma Yevi {F}(s:state 64 F)k:code s=Yi ->source_work YA static_check s=Some k ->k<=16.
Proof.
intros C W;set(body:=Yh guestFn_require_not_static).
assert(L:lookup_code Yi(strlit "require_not_static")(@nil(v 64))=Some(body,(FEMPTY,One)))by(apply Yx4;vm_compute;reflexivity).
rewrite YaO in W;cbn[static_check work_layer]in W;unfold YgK in W;cbn[extra.OPT_MMAP]in W;rewrite C,L in W.
destruct(clock s=?0)eqn:Tick;[injection W as<-;change(1<=16);lia|].
set(en:=set_locals FEMPTY(dec_clock s))in*;destruct(evaluate(body,en))as[[o|]u];[destruct o|];destruct(Ya4e YA body 15 eq_refl en)as(j&J&Cap);apply YaDM in J;rewrite J in W;injection W as<-;change(1+(j+0)<=16);lia.
Qed.
Lemma Yevj tail n:Yevf tail n ->Yevf(Seq static_check tail)(17+n).
Proof.
intros Budget F s t r k C Zero Run Good W;rewrite work_seq in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(Yaz YA static_check s)as(j&J);rewrite J in W;pose proof(Yevi s j C J)as Cap.
destruct(evaluate(static_check,s))as[o u]eqn:E;destruct o;[injection W as<-;change(1+j<=17+n);lia|].
destruct(Yer1 s u None C E)as(Same&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
assert(Zu:eval u(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yj u)(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
destruct(Yaz YA tail u)as(h&H);rewrite H in W;injection W as<-.
pose proof(Budget F u t r h Cu Zu Run Good H);change(1+(j+h)<=17+n);lia.
Qed.
End Qb6W.
Module Qb6X.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc Qao Qay QbM QU QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import QaV Qab QVB Qam Qb4i Qb6V Qb6W.
Fixpoint rejection_phrase_quote(fuel:nat)(p:prog 64):option N:=if Yd9J p then Some(1+Yevd)else match fuel with O=>None|S d=>match p with|Dec _ _ _ tail=>option_map(N.add(YA p)) (rejection_phrase_quote d tail) |Seq(panLang.Call(Some(None,None))f args as call)tail=>if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then option_map(N.add 17)(rejection_phrase_quote d tail)else match FLOOKUP Yi f with Some(_,(b,_))=>option_map(N.add(1+YA call))(rejection_phrase_quote d b)|None=>None end|_=>None end end.
Local Opaque evaluate dispatcher Yi Yd9J.
Theorem Yevk fuel:forall p price,rejection_phrase_quote fuel p=Some price ->Yd9H p/\Yevf p price.
Proof.
induction fuel as[|d IH];intros p price;cbn[rejection_phrase_quote];destruct(Yd9J p)eqn:First.
1,3:intros[= <-];split;[exact(Yd9K p First)|intros F s t r k C Zero Run _ W;exact(Yeve p s t r k First C Zero Run W)].
1:discriminate.
destruct p;try solve[intro Bad;change(None=Some price)in Bad;discriminate].
all:try solve[destruct(rejection_phrase_quote d p)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B);split;[exact(Yeqz _ _ _ _ R)|exact(Yevh _ _ _ _ _ B)]].
destruct p1;try discriminate.
match goal with k:option(option _*option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _&&_)%bool eqn:G.
- apply andb_true_iff in G as(Name&Args);apply bool_decide_spec in Name;subst;destruct l;[|discriminate Args].
destruct(rejection_phrase_quote d p2)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(Yer2 _ R)|exact(Yevj _ _ B)].
- destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[|discriminate].
destruct(rejection_phrase_quote d b)as[n|]eqn:Q;[|discriminate];intros[= <-];destruct(IH _ _ Q)as(R&B).
split;[exact(Yeqy _ _ _ _ _ _ Fn R)|exact(Yevg _ _ _ _ _ _ _ Fn R B)].
Qed.
Definition Yevl op:=match Ygr op dispatcher with|Some(route,Some leaf)=>option_map(N.add route)(rejection_phrase_quote 4 leaf)|_=>None end.
Theorem Yevm {F} op(s t:state 64 F)r k quote:Yevl op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YA dispatcher s=Some k ->Yd9G r/\Yj t=Yj s/\k<=quote.
Proof.
intros Check Arg C Zero Run Good W;unfold Yevl in Check.
destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Route;try discriminate Check.
destruct(rejection_phrase_quote 4 leaf)as[n|]eqn:Q;[|discriminate Check];injection Check as<-.
destruct(Yevk 4 leaf n Q)as(Reject&Budget).
destruct(Yl2 _ _ _ Route s Arg)as(_&Eq&Grade);rewrite Eq in Run;rewrite Grade in W.
destruct(Yaz YA leaf s)as(j&J);rewrite J in W;injection W as<-.
pose proof(Reject F s C Zero)as End;rewrite Run in End.
exact(conj(proj1 End)(conj(proj2 End)(proj1(N.add_le_mono_l j n cost)(Budget F s t r j C Zero Run Good J)))).
Qed.
End Qb6X.
Module Qb6Y.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc Qao Qay QbM QU QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import QaV Qab QVB Qam Qb6X.
Definition Yevn op:option N:=match Ygr op dispatcher with|Some(route,Some(Raise ex e))=>Some(route+YA(Raise ex e))|_=>None end.
Definition Yevo op:=match Yevn op with|Some n=>Some n|None=>Yevl op end.
Local Opaque evaluate dispatcher Yi.
Lemma Yevp {F} op(s t:state 64 F)r k quote:Yevn op=Some quote ->Ya s(strlit "op")op ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YA dispatcher s=Some k ->Yd9G r/\Yj t=Yj s/\k=quote.
Proof.
intros Check Arg Run Flow W;unfold Yevn in Check.
destruct(Ygr op dispatcher)as[[route[leaf|]]|]eqn:R;try discriminate Check.
destruct leaf;try discriminate Check;injection Check as<-.
destruct(Yl2 _ _ _ R s Arg)as(_&Path&Grade);rewrite Path in Run;rewrite Grade in W.
rewrite YaO in W;cbn[work_layer Yix]in W;injection W as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _), (eval s e);try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool;injection Run as<- <-;[split;[exact Logic.I|split;[reflexivity|lia]]|contradiction].
Qed.
Theorem Yevq {F} op(s t:state 64 F)r k quote:Yevo op=Some quote ->Ya s(strlit "op")op ->code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->source_work YA dispatcher s=Some k ->Yd9G r/\Yj t=Yj s/\k<=quote.
Proof.
unfold Yevo;destruct(Yevn op)as[n|]eqn:D;intros Q Arg C Zero Run Good W.
- injection Q as<-;destruct(Yevp op s t r k n D Arg Run Good W)as(No&Frame& ->);exact(conj No(conj Frame(N.le_refl _))).
- exact(Yevm op s t r k quote Q Arg C Zero Run Good W).
Qed.
End Qb6Y.
Module Qb6Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import asm.
Import panLang.
Import Qam Qa3 QcO Qao Qay QbS Qcm.
Import lemmas.
Import Qbg QbC QaC QbM.
Definition Yevr {F}(s:state 64 F):=exists pc size,eval s(Ybc(strlit "ev")0)=Some(ValWord pc) /\eval s(Ybc(strlit "ev")56)=Some(ValWord size) /\w2n size<=w2n pc.
Lemma Yevs {F}(s t:state 64 F)k:Yevr s ->evaluate(Yex,s)=(None,t) ->source_work YA Yex s=Some k ->Ya t(strlit "done")(n2w 1) /\Yj t=Yj s/\(k=9 \/k=16 \/k=28).
Proof.
intros(pc&size&Pc&Size&Over)E W.
destruct(Yahr _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)];[split;[apply YaS|auto]|].
destruct(Yahr _ _ _ _ _ Next J)as[(-> & ->)|(h&More&H& ->)];[split;[apply YaS|auto]|].
destruct(Yahs _ _ _ _ _ _ _ More H)as(v&z&g&P&Sel&Work& -> & ->).
change(eval s(Ybc(strlit "ev")0)=Some v)in P;rewrite Pc in P;injection P as<-.
set(en:=set_var(strlit "pc")(ValWord pc)s)in*.
assert(Gr:eval en(Cmp NotLower(Var Local(strlit "pc"))(Ybc(strlit "ev")56))=Some(ValWord(n2w 1))).
{ assert(A:Ya en(strlit "pc")pc)by apply YaS.
assert(B:eval en(Ybc(strlit "ev")56)=Some(ValWord size))by exact Size.
cbn[eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n.
rewrite(proj2(N.ltb_ge _ _)Over);reflexivity. }
rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;lazymatch type of Sel with context[eval ?st ?q]=>assert(Guard:eval st q=Some(ValWord(n2w 1)))by exact Gr end;rewrite Guard in Sel.
rewrite YaO in Work;cbn[work_layer]in Work;rewrite Guard in Work.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Sel,Work.
destruct(Yc5 _ _ _ _ Sel)as(v& [= <-] & ->).
split;[apply YcJ;[discriminate|apply YaS]|split;[reflexivity|right;right;injection Work as<-;reflexivity]].
Qed.
Theorem Yevt {F}(s t:state 64 F)k:Yevr s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->YbS s t k.
Proof.
intros Ex E W;destruct(Yahs _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YMn _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
assert(B:Yevr(YaZ s))by(destruct Ex as(pc&size&P&S&Max);exists pc,size;auto).
destruct(Yevs(YaZ s)mid j B Sel J)as(Done&Same&Cases).
exists mid,u,h;split;[exact Sel|split;[exact Done|split;[exact Same|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End Qb6Z.
Module Qb6a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import asm.
Import panLang.
Import Qa3 Qb7.
Lemma Yevu {F}(u fin:state 64 F)rest:Ya u(strlit "go")(n2w 0) ->frame_trace u fin rest ->fin=u/\rest=4.
Proof.
intros Off Trace;inversion Trace as[x End|x y last a b On Iter W T];subst;[auto|].
destruct(Yfo _ On)as(w&Guard&NZ&_).
cbn[Yap eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction NZ;reflexivity.
Qed.
End Qb6a.
Module Qb6b.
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
Import QJ Qab QT QN QcL QU Q6f Qgk.
Open Scope N_scope.
Import Parameters.
Import QnT QzZ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qam Qao Qay QbM Qlx QBT.
Lemma Yevv {F}(s:state 64 F)w:Ya s(strlit "snap")w ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->source_work YA Yd2S s=Some 7.
Proof.
intros A B.
assert(G:eval s journal_guard=Some(ValWord(n2w 0))).
{ cbn[journal_guard eval];unfold Ya in A;rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n,N.ltb_irrefl;reflexivity. }
change(source_work YA(Seq YAu(panLang.Return(Const(n2w 0))))s=Some 7).
assert(E:evaluate(YAu,s)=(None,s)).
{ unfold YAu;rewrite evaluate_eqn;cbn[evaluate_body];change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard;rewrite G;reflexivity. }
rewrite YaO;cbn[work_layer];rewrite E.
rewrite<-YaO.
assert(L:source_work YA YAu s=Some 4).
{ unfold YAu;rewrite YaO;cbn[work_layer];unfold QaP.Yam;rewrite G;reflexivity. }
rewrite L;reflexivity.
Qed.
Import QkZ Qd1 QAA.
Lemma Yevw {F}(s t:state 64 F)arg w k:code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->source_work YA(Call(Some(None,None))(strlit "state_restore")[arg])s=Some k ->k=YA(Call(Some(None,None))(strlit "state_restore")[arg])+7.
Proof.
intros C A Size E W.
destruct(YCb _ _ _ _ _ E W)as(vs&p&ls&sh&rv&z&j&Args&L&Run&J&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd2S,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
erewrite(Yevv _ w)in J;[now injection J as<-|reflexivity|exact Size].
Qed.
Lemma Yevx {F}(s t:state 64 F)w rv k:code s=Yi ->eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->source_work YA(Yh guestFn_frame_epilogue)s=Some k ->k<=22.
Proof.
intros C A Size E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YaaS p _ _ _ _ _(fun a b v H=>YiM p eq_refl a b _ H)E W)as(mid&g&h&Choose&G&End&H& ->)end.
rewrite YaO in H;injection H as<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
rewrite YaO in G;cbn[work_layer]in G.
destruct(eval s _)as[[[flag]| |]|]eqn:Guard in Choose;try discriminate Choose;rewrite Guard in G.
destruct(negb _)eqn:Which in Choose;rewrite Which in G.
- destruct(Yaz YA(Call(Some(None,None))(strlit "state_restore")[Ybc(strlit "cur_cont")24])s)as(j&J).
pose proof J as J';rewrite YaO in J';cbn[work_layer]in J';unfold Ybc,YfP in J';rewrite J' in G;injection G as<-.
assert(P:j=12)by exact(Yevw s mid(Ybc(strlit "cur_cont")24)w j C A Size Choose J). subst j;change(22<=22);lia.
- injection G as<-;change(11<=22);lia.
Qed.
Import FrameIterationWork Qcm Qf0 Qbg Qa3 QbC QaZ.
Lemma Yevy {F} (s t:state 64 F)w k:code s=Yi ->Ya s(strlit "done")(n2w 1) ->eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->evaluate(Ybo,s)=(None,t) ->source_work YA Ybo s=Some k ->k<=51/\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Snap Size Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Yaph _ _ _ _ _ _ On E W)as(j&Selected&J&K).
destruct(YMn _ _ _ _ _ Selected J)as(u&a&b&Skip&A&Remaining&B& ->).
rewrite evaluate_eqn in Skip;injection Skip as<-;rewrite YaO in A;injection A as<-.
destruct(YMn _ _ _ _ _ Remaining B)as(z&c&d&Epi&Cost&Branch&U& ->).
pose proof(YdD1 _ _ w C Snap Size Epi)as Data.
destruct(YCb _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&fin&g&Args&L&Run&G& -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
pose proof(Yevx(set_locals ls(dec_clock s))fin w rv g C Snap Size Run G)as CheapEpi.
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(R:eval start(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yj start) (Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ybc(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in*;rewrite R;reflexivity).
destruct(Yaph _ _ _ _ _ _ Ctl Branch U)as(h&Finish&H& ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YMb YA 0 YoO 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+g)+(7+h))))in K;lia.
- destruct(Ya5 _ _ _ _ Finish)as(x&_&More);destruct(Ya5 _ _ _ _ More)as(y&_&Put).
destruct(Yc5 _ _ _ _ Put)as(v& [= <-] & ->);apply YaS.
Qed.
Lemma Yevz {F} (s t:state 64 F)w k:code s=Yi ->eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)journal_key=Some(ValWord w) ->eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->YbS s t k ->4+k<=86.
Proof.
intros C Snap Size Root(mid&u&j&_&D&Same&Run&J&End&Which).
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Same;exact C).
assert(Sm:eval mid(Ybc(strlit "cur_cont")24)=Some(ValWord w))by(change(eval(Yj mid) (Ybc(strlit "cur_cont")24)=Some(ValWord w));rewrite Same;exact Snap).
assert(Nm:FLOOKUP(globals mid)journal_key=Some(ValWord w))by(change(FLOOKUP(globals(Yj mid))journal_key=Some(ValWord w));rewrite Same;exact Size).
assert(Rm:eval mid(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by(change(eval(Yj mid) (Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(Yevy mid u w j Cm D Sm Nm Rm Run J);lia.
Qed.
Import QvL QfD.
Theorem Yew0 {F}(s t:state 64 F)k:code s=Yi ->YdD3 s ->YbS s t k ->4+k<=86.
Proof.
intros C[K Cases]Step.
assert(R:eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ unfold Yl5 in K;cbn[eval]in K.
destruct(eval s(Ybc(strlit "cur_cont")16))as[[[kind]| |]|]eqn:E;try discriminate K.
cbn[ValWord word_cmp]in K;destruct(bool_decide(kind=n2w 0))eqn:B in K;[apply bool_decide_spec in B;subst;reflexivity|discriminate K]. }
destruct Cases as[Clean|(w&A&B)].
- pose proof(Yapj s t k C Clean R Step);lia.
- exact(Yevz s t w k C A B R Step).
Qed.
End Qb6b.
Module Qb6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork QaC.
Import Parameters.
Import QKF Qdz QAA QsM Qlx QaZ QfD QeG Qm2 Qam QvL Qcs Qjc QcG QkS Qby Q6P Qb6C Qb6a QB9 Qb6Z Qcm QcO QaC Qb6b.
Definition YB2 {F}(s:state 64 F):= (Yaxi s \/Yevr s) /\YdD3 s.
Theorem Yew1 {F}(s t:state 64 F)k:mapped s ->YdD3 s -> (forall u j,evaluate(YR,dec_clock s)=(None,u) ->source_work YA YR(dec_clock s)=Some j ->YbS(dec_clock s)u j) ->frame_trace s t k ->k<=90/\(Yj t=Yj s \/exists ep fin,Yj ep=Yj s/\ evaluate(YoO,ep)=(None,fin) /\Yj t=Yj fin).
Proof.
intros M(Kind&Quiet)AtCleanup Trace.
remember s as entry eqn:Entry in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(4<=90);lia|left;reflexivity].
- set(step:=dec_clock s)in*.
pose proof(AtCleanup u j Iter J)as Cleanup.
pose proof(Yew0 step u j(proj1 M)(conj Kind Quiet)Cleanup)as Price.
destruct Cleanup as(mid&last&h&Select&Done&Frame&Finish&_&Last&_).
change(Yj mid=Yj s)in Frame.
assert(Cm:code mid=Yi)by(change(code(Yj mid)=Yi);rewrite Frame;exact(proj1 M)).
assert(Same:forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ intros ep Epi;destruct Quiet as[Clean|(w&Snap&Count)].
- apply(YdCm mid ep Cm);[change(eval(Yj mid)(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Frame;exact Clean|exact Epi].
- apply(YdD1 mid ep w Cm);[change(eval(Yj mid)(Ybc(strlit "cur_cont")24)=Some(ValWord w));rewrite Frame;exact Snap|rewrite(f_equal(@globals _ _)Frame:globals mid=globals s);exact Count|exact Epi]. }
assert(Km:eval mid Yl5=Some(ValWord(n2w 1)))by(exact(eq_trans(f_equal(fun x=>eval x Yl5)Frame)Kind)).
destruct(Yeup mid last Done Same Km Finish)as(ep&Ep&Root).
assert(Off:Ya u(strlit "go")(n2w 0)).
{ destruct(Yd3 _ _ _ _ _ _ Iter)as(v&after& [= <-] &Body& ->).
destruct(Ya5 _ _ _ _ Body)as(first&Take&Next).
change(evaluate(Yex,YaZ step)=(None,first))in Take;rewrite Select in Take;injection Take as<-.
change(evaluate(Ybo,mid)=(None,after))in Next;rewrite Finish in Next;injection Next as<-.
apply YcJ;[discriminate|exact(YbMy ep last Root)]. }
destruct(Yevu _ _ _ Off Tail)as(-> & ->).
split;[lia|right];exists ep,last;exact(conj(eq_trans Ep Frame)(conj Root Last)).
Qed.
Theorem Yew2 {F}(s t:state 64 F)k:mapped s ->YB2 s ->frame_trace s t k ->k<=90/\(Yj t=Yj s \/exists ep fin,Yj ep=Yj s/\ evaluate(YoO,ep)=(None,fin) /\Yj t=Yj fin).
Proof.
intros M(Needs&Unmodified);apply Yew1;[exact M|exact Unmodified|].
intros u j Iter J;set(step:=dec_clock s)in*.
destruct Needs as[[H|H]|Ex];[exact(Yaxh step u j H Iter J)| |exact(Yevt step u j Ex Iter J)].
destruct(Yaou step u j H Iter J)as(mid&z&h&S&D&Eq&R&W&Last&Cost);exists mid,z,h;auto 10.
Qed.
Theorem Yew3 {F}(s t:state 64 F)rv k:mapped s ->YB2 s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YA driver s=Some k ->k<=95/\(Yj t=Yj s \/exists ep fin,Yj ep=Yj s/\ evaluate(YoO,ep)=(None,fin) /\Yj t=Yj fin).
Proof.
intros M Ready Run Work;destruct(Yai4 s t rv k Run Work)as(fin&j&Trace&End& ->).
destruct(Yew2(set_var(strlit "go")(ValWord(n2w 1))s)fin j M Ready Trace)as(Bound& [Same|(ep&last&Eq&Root&Final)]).
- split;[lia|left;exact(eq_trans End Same)].
- split;[lia|right;exists ep,last;exact(conj Eq(conj Root(eq_trans End Final)))].
Qed.
Section Registered.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yew4(s t:state 64 F)rv:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YB2 s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Owned Room Ready Run Reg.
destruct(Yaz YA driver s)as(k&Work).
destruct(proj2(Yew3 s t rv k M Ready Run Work))as[Same|(ep&fin&E&Root&Back)].
- split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)|intros a _;exact(f_equal(fun x=>memory x a)Same)].
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
destruct(Yerb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ep fin Me Owned Room Root(YgR s ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Reg))as(G&W).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Back G)|].
intros a A;exact(eq_trans(f_equal(fun x=>memory x a)Back)(eq_trans(W a A)(f_equal(fun x=>memory x a)E))).
Qed.
End Registered.
End Qb6c.
Module Qb6d.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qay QbM QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6Y FrameIterationWork Qcm QaF QbS QcO.
Definition Yew5(op:word 64):=option_map(fun j=>44+j+95) (Yevo op).
Theorem Yew6 {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k -> (forall pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yevo(w2w b)=Some price) ->YVK t/\exists pc(b:word 8)cap,eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ Yew5(w2w b)=Some cap/\k<=cap.
Proof.
intros C Empty Run W NotClean Quoted.
destruct(Yaov s t k C Run W)as[Clean|(pc&b&z&j&Pc&Fetch&J&Either)];[contradiction|].
destruct(Quoted pc b Pc Fetch)as(price&Price).
set(en:=Ya2(Ybp(YaZ s)pc)(w2w b))in*.
destruct Either as[(rv&E&_)|(ex&h&E&Stopped&Handler&Cost)].
- exact(False_rect _(proj1(Yevq _ en z _ j price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj2(proj2(Yevq _ en z _ j price Price eq_refl C Empty E eq_refl J)))as Bound.
split;[exact Stopped|exists pc,b,(44+price+95);split;[exact Pc|split;[exact Fetch|split;[unfold Yew5;now rewrite Price|lia]]]].
Qed.
Definition Yew7:=List.map(fun b=>Yew5(n2w(N.of_nat b))) (List.seq 0 256).
Definition Yew8:=List.fold_right(fun(q:option N)n=>match q with Some k=>N.max k n|None=>n end)0.
Definition Yew9:=Eval vm_compute in Yew8 Yew7.
Lemma YewA:Yew8 Yew7=Yew9.
Proof. vm_compute;reflexivity. Qed.
Lemma YewB qs k:List.In(Some k)qs ->k<=Yew8 qs.
Proof.
induction qs as[|q rest IH];[contradiction|].
intros[E|In];[subst q;apply N.le_max_l|].
specialize(IH In);destruct q;[exact(N.le_trans _ _ _ IH(N.le_max_r _ _))|exact IH].
Qed.
Theorem YewC(b:word 8)cap:Yew5(w2w b)=Some cap ->cap<=Yew9.
Proof.
intros Price;rewrite<-YewA;apply YewB.
unfold Yew7;apply List.in_map_iff;exists(N.to_nat(w2n b));split.
- rewrite N2Nat.id;exact Price.
- apply List.in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qb6d.
Module Qb6e.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qay QbM QU QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6Y FrameIterationWork Qcm QaF QbS QgH Qh6.
Theorem YewD {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k -> (forall pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yevo(w2w b)=Some price) ->exists en last rv err,Yj en=Yj s/\Ya en(strlit "err")err/\ evaluate(YnY,en)=(Some(panSem.Return rv),last) /\Yj t=Yj last.
Proof.
intros C Empty Run W Op Byte.
destruct(Ym9 s t k C Run W)as[Clean|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
destruct(Byte pc b Pc Fetch)as(price&Price).
set(site:=Ybp(YaZ s)pc)in*.
destruct(YhL site u _ j C Fetch Call Grade)as(z&g&J& [(rv&E&_)|(ex&h&E&Handler&H&_)]).
- exact(False_rect _(proj1(Yevq _(Ya2 site(w2w b))z _ g price Price eq_refl C Empty E Logic.I J))).
- pose proof(proj1(proj2(Yevq _(Ya2 site(w2w b))z _ g price Price eq_refl C Empty E eq_refl J)))as Same.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u ex Cz eq_refl Handler)as(err&ls&v&rv&Id&Arg&Body&Finish).
exists(set_locals ls(dec_clock caught)),v,rv,err;exact(conj Same(conj Arg(conj Body(eq_trans End Finish)))).
Qed.
End Qb6e.
Module Qb6f.
Import Qb6e Qa4.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qay QbM QU QT QN Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qab Qam.
Import Qb6Y FrameIterationWork Qcm QaF QbS Qh6 QfP QbQ QaG QEJ QvL QfD QQ.
Theorem YewE {F}(s t:state 64 F)k:code s=Yi ->eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->~YbS s t k -> (forall pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yevo(w2w b)=Some price) ->exists en last rv err,Yj en=Yj s/\Ya en(strlit "err")err/\ evaluate(YnY,en)=(Some(panSem.Return rv),last) /\Yj t=Yj last.
Proof. exact(YewD s t k). Qed.
Local Example exception_root_keys:forallb(fun key=>call_global_check key(preserves_key key 5)YnY) [strlit "cur_cont";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YewF {F}(s t:state 64 F)ev rec err rv w:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->YdD3 t.
Proof.
intros M E A Fr Cur Gap Kind Snap J Err Run.
destruct(Ypr s t ev rec err rv _ exception_root_keys M E A Cur Fr Gap Err Run)as(Keys&Words).
assert(Ct:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(now left);exact Cur).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&H&_);change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia).
assert(Read:forall i,i<104 ->i<>32 ->eval t(Ybc(strlit "cur_cont")i)=eval s(Ybc(strlit "cur_cont")i)).
{ intros i B No;unfold Ybc;cbn[eval];rewrite(YdQ s _ _ _ Cur),(YdQ t _ _ _ Ct).
cbn[ValWord mem_load mem_load_f is_wf_shape];rewrite Dom.
destruct(classical_dec _);[rewrite Words by(exact(YcNN ev rec rec i Gap Fit(or_introl eq_refl)B No))|];reflexivity. }
split;[unfold Yl5;cbn[eval];rewrite Read by lia;rewrite Kind;reflexivity|].
right;exists w;split;[rewrite Read by lia;exact Snap|rewrite Keys by(right;now left);exact J].
Qed.
End Qb6f.
Module Qb6g.
Import Qb6Y Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap QbQ Qgk QaG QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap QbS FrameIterationWork.
Import Parameters.
Import Qlx QfD QeG Qam QvL Qcs Qjc QcG Qby Qcm Qb6c Qb6f Qb6d QaG.
Definition YewG {F}(s:state 64 F):=forall pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) ->exists price,Yevo(w2w b)=Some price.
Definition YCI {F}(s:state 64 F):=exists ev rec w,YF s ev/\YH ev/\scratchStart<=w2n rec/\empty_word s/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n ev/\ eval s(Ybc(strlit "cur_cont")16)=Some(ValWord(n2w 0)) /\ eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) /\ eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0)) /\YewG s.
Theorem YewH {F}(s t:state 64 F)rv k(P:state 64 F->Prop):mapped s ->YCI s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YA driver s=Some k -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall x y,mapped x ->evaluate(YoO,x)=(None,y) ->P x ->P y) -> (forall en last err val,Yj en=Yj s ->Ya en(strlit "err")err ->evaluate(YnY,en)=(Some(panSem.Return val),last) ->P en ->P last) ->P s ->k<=99+Yew9/\P t.
Proof.
intros M(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Kind&Snap&Count&Empty&Byte)Run Work Frame Finish Handler Ps.
destruct(Yai4 s t rv k Run Work)as(fin&j&Trace&End& ->).
set(head:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Final:forall(a b:state 64 F),mapped a ->P a -> (Yj b=Yj a \/exists ep last,Yj ep=Yj a/\evaluate(YoO,ep)=(None,last) /\Yj b=Yj last) ->P b).
{ intros a b Ma Pa[Same|(ep&last&E&Root&Fm)];[exact(Frame a b Same Pa)|].
apply(Frame last b Fm);apply(Finish ep last);[change(mapped(Yj ep));now rewrite E|exact Root|exact(Frame a ep E Pa)]. }
remember head as start eqn:Start in Trace;destruct Trace as[x Off|x u fin j rest On Iter J Tail];subst x.
- split;[change(5+4<=99+Yew9);lia|exact(Frame s t End Ps)].
- set(step:=dec_clock head)in*.
assert(Um:YdD3 head).
{ split;[unfold Yl5;cbn[eval];change(eval head(Ybc(strlit "cur_cont")16))with(eval s(Ybc(strlit "cur_cont")16));rewrite Kind;reflexivity|right;exists w;auto]. }
destruct(classic(YbS step u j))as[Cleanup|Non].
+assert(All:forall z n,evaluate(YR,dec_clock head)=(None,z) ->source_work YA YR(dec_clock head)=Some n ->YbS(dec_clock head)z n).
{ intros z n E W;fold step in E,W;rewrite Iter in E;rewrite J in W;injection E as<-;injection W as<-;exact Cleanup. }
destruct(Yew1 head fin _ M Um All(frames_stepped head u fin j rest On Iter J Tail))as(B&Ef).
split;[lia|exact(Frame fin t End(Final head fin M(Frame s head eq_refl Ps)Ef))].
+destruct(Yew6 step u j(proj1 M)Empty Iter J Non Byte)as(Stop&pc&b&cap&Pc&Fetch&Price&Cost).
destruct(YewE step u j(proj1 M)Empty Iter J Non Byte)as(en&last&val&err&Begin&Arg&Body&Last).
change(Yj en=Yj s)in Begin.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Begin;exact M).
assert(Ml:mapped last)by(exact(YI _ _ _ _ Body Me)).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Last;exact Ml).
assert(After:YdD3 last).
{ apply(YewF en last ev rec err val w Me);try assumption;match goal with|- ?Z=>let app:=eval pattern en in Z in lazymatch app with ?Q _=>change(Q(Yj en));rewrite Begin;assumption end end. }
assert(Settled:YB2 u)by(split;[left;right;exact Stop|change(YdD3(Yj u));rewrite Last;exact After]).
destruct(Yew2 u fin rest Mu Settled Tail)as(Bound&Ef).
pose proof(YewC b cap Price);split;[lia|].
apply(Frame fin t End);apply(Final u fin Mu);[exact(Frame last u Last(Handler en last err val Begin Arg Body(Frame s en Begin Ps)))|exact Ef].
Qed.
End Qb6g.
Module Qb6h.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qby QaD Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Qb6K Qb6F QaD Qas.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaH.
Section PairedDispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Local Abbreviation G:= (YWP bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)).
Hypothesis cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
End PairedDispatch.
End Qb6h.
Module Qb6i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qt5.
Import Qa2.
Import FrameIterationWork Qby Qas Qb5 ProtectedGlobal Qag Qab QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qev Qag QaF FrameIterationWork QaH.
Local Example dispatch_keeps_storage_name:keeps_key(Yag true)Yht Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb6U Qbv.
  Definition YewI {F}(buf tx:word 64)(s:state 64 F):=w2n buf<=w2n(load_table(memory s)tx 40).
    Import Parameters.
  End Qb6i.
Module Qb6j.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qat QfS Qa9 Qbv QaJ Qae QadB Qdr.
Lemma YewJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YeB s(load_table(memory s)msg 152) ->YeB s(load_table(memory s)msg 160) ->exists other,YdB6 s hp msg other.
Proof.
intros(h&old&fresh&warm&H&Al&Hi&Bs&Tx&Fence&Msg&Bound&BG&TG&Bl&Tr&W&G&ND&Owned)Heap EA EB.
unfold Yn in H;rewrite Heap in H;injection H as ->.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
unfold load_table in EA,EB;unfold Yl in Sa,Sb;rewrite Sa in EA;rewrite Sb in EB.
exists(old++fresh),a,b;split;[exact W|split;[left;exact EA|split;[left;exact EB|eexists;split;[exact G|exact ND]]]].
Qed.
End Qb6j.
Module QnJ.
Import QFb Qby Qai Qaa.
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
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbX Qd7 Qbv.
Definition YbF {F}(s:state 64 F)msg:=w2n msg+176<=w2n(load_table(memory s)msg 152) /\w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160).
Lemma YewK input ctxt s0 k wrapper msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->Ya wrapper(strlit "m")msg ->YbF wrapper msg.
Proof.
intros D start W U P Time Name;destruct(YcyA input ctxt s0 k wrapper msg lower D W U P Time Name)as(a&b&hp& (_&A) & (_&B) &_&Low&Order&_).
unfold YbF,load_table;unfold Yl in A,B;rewrite A,B;exact(conj Low Order).
Qed.
Lemma Ysb {F}(s t:state 64 F)msg:w2n msg+176<=dimword 64 ->(forall addr,YD msg 176 addr ->memory t addr=memory s addr) ->YbF s msg ->YbF t msg.
Proof.
intros Fit Keep;unfold YbF,load_table;rewrite !Keep by(unfold YD;rewrite Yq by lia;lia);trivial.
Qed.
End QnJ.
Module QoN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QPM QaP Qab Qai QLC Qlf QvP Qh5 QqB QM0 Qcb.
Section Loop.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(YlW bo arr pl rows n bs(fun c=>c=ws)).
Definition YgP(s:state 64 F):=mapped s/\ inv s/\ Yl s bo 24=Yl first bo 24/\ Yql s bs bo arr.
Local Abbreviation guard:=YgP.
Lemma YewL u v:Yj v=Yj u ->guard u ->guard v.
Proof.
intros E(Mu&Iu&Word&Rows);split.
- change(mapped(Yj v));rewrite E;exact Mu.
- split;[exact(YeYm bo arr pl rows n bs _ u v Mu E Iu)|].
split;[change(Yl(Yj v)bo 24=Yl first bo 24)|change(Yql(Yj v)bs bo arr)];rewrite E;assumption.
Qed.
Theorem YewM en:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v) ->reached QG.entry_call start Yae en ->lower<=clock en ->guard en.
Proof.
intros M B U P Seed Body At Cut.
refine(Yefj start lower guard YewL _ Body en M At Cut Seed).
intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(Yej4 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YeYk start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YeAj start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Loop.
End QoN.
