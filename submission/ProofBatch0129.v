From Candidate Require Import ProofBatch0090 ProofBatch0054 ProofBatch0077 ProofBatch0125 ProofBatch0071 ProofBatch0047 ProofBatch0089 ProofBatch0085 ProofBatch0093 ProofBatch0080 ProofBatch0097 ProofBatch0006 ProofBatch0035 ProofBatch0023 ProofBatch0000 ProofBatch0120 ProofBatch0040 ProofBatch0046 ProofBatch0011 ProofBatch0076 ProofBatch0105 ProofBatch0095 ProofBatch0063 ProofBatch0073 ProofBatch0019 ProofBatch0007 ProofBatch0002 ProofBatch0055 ProofBatch0051 ProofBatch0020 ProofBatch0067 ProofBatch0070 ProofBatch0069 ProofBatch0034 ProofBatch0001 ProofBatch0005 ProofBatch0068 ProofBatch0024 ProofBatch0039 ProofBatch0012 ProofBatch0114 ProofBatch0013 ProofBatch0044 ProofBatch0053 ProofBatch0003 ProofBatch0021 ProofBatch0056 ProofBatch0036 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0032 ProofBatch0115 ProofBatch0078 ProofBatch0045 ProofBatch0042 ProofBatch0041 ProofBatch0014 ProofBatch0061 ProofBatch0037 ProofBatch0029 ProofBatch0059 ProofBatch0010 ProofBatch0028 ProofBatch0104 ProofBatch0062 ProofBatch0128 ProofBatch0103 ProofBatch0058 ProofBatch0025 ProofBatch0022 ProofBatch0126 ProofBatch0127 ProofBatch0065 ProofBatch0057 ProofBatch0072 ProofBatch0075 ProofBatch0052 ProofBatch0113 ProofBatch0074 ProofBatch0004 ProofBatch0124 ProofBatch0122 ProofBatch0092 ProofBatch0018 ProofBatch0111 ProofBatch0079 ProofBatch0123 ProofBatch0081 ProofBatch0091 ProofBatch0086 ProofBatch0066 ProofBatch0094 ProofBatch0096 ProofBatch0106 ProofBatch0060 ProofBatch0082 ProofBatch0083 ProofBatch0101 ProofBatch0100 ProofBatch0121 ProofBatch0084 ProofBatch0107 ProofBatch0099 ProofBatch0008 ProofBatch0098 ProofBatch0009 ProofBatch0088 ProofBatch0118 ProofBatch0087 ProofBatch0043 ProofBatch0064 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0108 ProofBatch0102 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith Relations List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcXx.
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
Import QbOS Qat Qy9 Qgz QYA Qb4h Qau.
Open Scope N_scope.
  Theorem Yial {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:YfX bs pl rows n bo arr tx log buf msg fence first x frames -> (exists addr,Yj7 x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->exists address lo prior,w2n tx<=lo/\low<=lo/\ Yr8 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ YS2 lo prior/\ YiMi x prior(YiMm bs tx msg fence first x frames lo).
Proof.
intros(_&_&_&address&old&prior&Lower&Live&Floor&Gap) (addr&other&Second&High).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YfyH x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior other Live Second)as(small&Meet&Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A&B);exact(N.max_lub _ _ _(Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R(proj1(proj1(Spec _)J))b len c k _ S).
destruct Ob as[A|(Above&Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End QcXx.
Module QcXy.
Import QcXx.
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
Import QaC Qmq QcC Qb4m Qt4 QbbP Qat QdQ QQ Qo5 Qgz QN Qar Qau Qae QfR Qdw QaT Qy9 Qbq2 QaE Qfk Qcu Qxr QaL.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yiam {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->YJK x y log ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->forall low,(exists addr,Yj7 x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->exists address lo,low<=lo/\ Yh2S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(fun r=>forall ws item,Yaz x ws item ->Yau(YV r)item)y lo.
Proof.
intros M Links(Before&After&Bo&Arr&_)Run Pass Store low Extra.
pose proof Store as((ws&item&Gaps&Placed&Live&Rt) &_).
destruct(Yial x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)as(address&lo&prior&Lower&High&Rx&Floor&Gap).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn&inner&_&_&Dir&_&Tables&_).
pose proof Tables as(h&os&fs&wm&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YgVR x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Regs Before ltac:(lia)Run Rx)as Ry.
destruct(YgVQ y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L&Rows&Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_& (_&_&_&_&_& (top&old&fresh&warm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,Yn x hp ->Ybj x hp row ->Ygm prior(Yq row) ->forall u j,YV row u j ->YU b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large].
- pose proof(proj1(YJa x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt(or_intror(or_intror Seg))Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold YU in Clear|-*;tauto.
Qed.
End QcXy.
Module Qu0.
Import Qy9.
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
Import QaC QcC Qb4m Qt4 QbbP Qat QdQ QQ Qgz QN Qau Qae QcXy Qbq2 Qvp Qtr Qey Quw Ql3 QJ Qab Qcu Qdw Qfk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YpC {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists hp0 outer sources hp old fresh warm,Yn t hp0/\YhW t tx hp0 outer sources/\ YhC t hp0 sources(Ydd sources) /\ (forall w q,Yaz before w q ->Yau(Ydd sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YgV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yav row=32 ->low<=w2n(Yq row) /\ Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.
Definition Yian {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall low,(exists addr,Yj7 x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->YpC low t before bs pl rows n bo arr tx log buf msg fence first.
Lemma Yiao {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:Yian x t t bs pl rows n bo arr tx log buf msg fence first -> (forall w q,Yaz before w q ->Yaz t w q) ->Yian x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h&outer&src&hp&o&f&a&Ptr&Dir&Ready&Clear&Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj(fun w q Q=>Clear w q(Back w q Q))Other)))).
Qed.
  Theorem Yiap {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:mapped x ->Yaw x ->YbV bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,ep) ->YJK x ep log ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(YoN,ep)=(None,fin) ->Yl t=Yl fin ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yaz x ws item ->Yaz t ws item ->Yian x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(Yiam x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)as(address&lo&Low&Live).
pose(Good:=fun r=>forall w q,Yaz x w q ->Yau(YV r)q).
destruct(Yh2U bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t lo(or_intror(ex_intro _ ep(ex_intro _ fin(conj(YI _ _ _ _ Epi M)(conj Live(conj Root End)))))))as(s&Safe&Mem&Dom&Byte&Heap).
destruct(Yh2T bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t s lo Safe Mem Dom Byte Ts)as(hp0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peers&Floor&Pair&Layout&Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,Yn s p ->Yn t p)by(unfold Yn;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k(r&I&W&S)B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P&Al&Lim&_&_&_&_&_&Bs0&Ts0&_).
refine(YrP s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout(H _ P)Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
+now rewrite Bs,Bs0.
+now rewrite Ts,Ts0.
+intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High&Clear&_);split;[lia|exact Clear].
Qed.
End Qu0.
Module QcXz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import words.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qez Qck QhH QhN Qj8 QbM Qct QcQ Qb7 Qbk QbW Qat QeW QvZ Qeo Qks Qp8 QauW Qauf Qaue QvU QauX Qie Qts Qaud QfN QZ QT Qag QU Qeh Qan QcJ Qah QE0 QQ QcR Qbb Qbh QtZ Qac Qai QbC QeM Qaf QJ Qab QxB QY QN Qar Qau QG Qay QaT Qae Qa7 QbA Qa0 Qcy Qg5 Qad Qhu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiaq {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya2 t bs pl rows n bo arr tx log builder/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdC(Ybz bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeE s hp directory parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(YnP s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd2z s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Yp0 s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBE s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y5a _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(YhH _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeCc s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(YhYv s t hp top directory parts parts records zones area index Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(YhH _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem Yiar {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)area:let builder:=BuilderKeyBuffer buf in let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in Ya2 s bs pl rows n bo arr tx log builder ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall a,YcJ key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yq q<>tab/\YV q b len) /\YA b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yo4 t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeB3 s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(YqQ s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeBK s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(Ye9F hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeD0 hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YhYv s t hp top directory parts more records zones area index Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem Yias {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in let addr:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,owns b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YYV s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(YcyV en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(Yiar en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yq item)addr(n2w 1)rv(fun _ _=>False)area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya2(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YYV fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.
Lemma Yiat {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in let key:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n key)52 ->Ya2 t bs pl rows n bo arr tx log builder/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeE s hp directory parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YCL s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y6M s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(Ye9R s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(Ye9b s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeBH s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(YhYv s t hp hp directory parts parts records zones area item Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydn s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem Yiau input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor area:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)s ->Ya2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(YoU input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yv0 input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeB1 s t(YD bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(Yiat s t bs pl rows n bo arr tx log buf cell directory floor area Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yiat s u bs pl rows n bo arr tx log buf cell directory floor area Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yias u mid bs pl rows n bo arr tx log buf cell directory floor area Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(Yiat mid t bs pl rows n bo arr tx log buf cell directory floor area Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
Theorem Yiav input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->Yo4 en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yo4 last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeE en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvq en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeCa input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeCd input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkD en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeE en hp directory parts records zones b len ->forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(YnP en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yaf false)=FLOOKUP(globals en)(Yaf false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YhYv en last hp top directory parts parts records zones area item Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(YhH _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QcXz.
Module QcY0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import Qez Qck Qwl QaC Qct QaD QcQ Qb7 Qbk Qat QZ QT QU QY5 QZf Q5R Qqa Qaw Qan Qaa Qao QcJ Qah QQ Qacg Qa9 Qha QC7 QVV Qbh Qxv QI9 Qavb Qac QacH Qai Qhk QbC QbB QJ Qab QxB QcXz Qdi Qfn QhD QY QN Qar Qte Qau QG Qay QaT Qae QdC QbA Qa0 Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiaw {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor area:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yd6R fee,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Yiaq s t hp hp bs pl rows n bo arr tx log buf cell directory floor area M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yiax {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret area:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaJ]else tx_rows) ->Yj s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcJ key(record_key_size row)a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yo9 s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yd1 s hp owns(old++fresh))by(eapply YcxM;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->Yd1 s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yau owns item).
{ intros h os fs P Bl Tr All item I.
destruct(YqQ s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd36 s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd36 s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(Yiar s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Definition YWu area(s:state 64 F):=YaV s bs tx msg fence first owns/\ Yo4 s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma Yiay area(s t:state 64 F):Yl t=Yl s ->YWu area s ->YWu area t.
Proof.
intros Frame(Tables&C);split.
- change(YaV(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YYV s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.
Theorem Yiaz area(s t:state 64 F)addr:mapped s ->YWu area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yd5 8 "addr",s)=(None,t) ->YWu area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybo s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(Yiay area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yq item))by(change(Yj(Yl ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yiax ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yq item)addr(n2w 1)ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yiay area fin t Exit(conj Warm Final)).
Qed.
Theorem Yib0 area(s t:state 64 F)addr ret:mapped s ->YWu area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YWu area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(Yiay area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yq item))by(change(Yj(Yl ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(Yiax ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaJ(Yq item)addr(n2w 1)val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yiay area fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Theorem Yib1 area(s t:state 64 F)addr rv:mapped s ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns(YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area) (Yiay bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area) (Yiaz bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area) (Yib0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)s t addr rv).
Qed.
End OwnedAccountLookup.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsP:=(Yh guestFn_get_code).
Theorem Yib2 input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yib1 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yo9 en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd6f input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yiav input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yib3 input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@Yiay HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite YwG in Run,Site.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yib2 input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Yj6 _ _ _ _ End))).
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys YgK b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yo9 b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YIw b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Yiaq b mid hp top bs pl rows count bo arr tx log buf cell directory floor area Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yib4 input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaL dispatch ->reached YaL dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\ (forall a,Ylg dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YWu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@Yiay HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(Yib3 input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsP,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yo9 code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yiau input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd7c input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YYV post t bs pl rows count bo arr tx log buf cell directory floor area(eq_trans Exit(eq_trans Exit'(Yj6 _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcY0.
Module QcY1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q5V QacJ Qavk Qacg Qdi QaC Qck Qat QeW Qdr Qks Qeh Qju QT0 Qcy Qbk QbC Qa0 QcJ QbA Qau Qa7 Qct Qar Qae QaK QY5 Qjc QaS Qag QbW Qab QU QZ QN QJ QQ QxB Qmi Qavl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yib5 {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory area: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->w2n tx<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaV t bs tx msg fence first owns/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd6T s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd6S s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaK(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YHv(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yap _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YA b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd6m s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEA s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya2 s bs pl rows n bo arr tx log builder)by(exact(Yo9 s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yd1 s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(YqQ s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yq r<>tab).
{ destruct(Ybo _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yq selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yq pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yq(old++fresh)++map Yq pre) (map Yq post)(Yq selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(Ye9W s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeE s hp directory segments records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(YnP s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaC t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yf3 s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YhH _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads)item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yp0 s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(YqQ t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YhYv s t hp top directory segments segments records zones(Yc0 area tx)item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcY1.
Module QcY2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qck QaC Qct Qb7 QDf QbW Qat Qavp QZ QT Qag Qcc QlZ QU QacB QY5 QacR QacO QbqP QZf Qxi Q12 Qoo QEj Qaw Q9A QbqQ Qb5O QbS Qaci Qcl QacL Q7l QacK Qan Qaa Qao Qn5 Qah Qb53 Qb5P Qb55 QT2 QaK QQ Qacg Qa9 Qno QI9 QbqY Qac QacH Qai Qbn QkV Qhk Q67 QacG QJ QaW Qab Qdi QNC QY QN Qar Qkk Qau QG QEv Qay QaT Qavi Qavh Qae QbA Qba Qa0 Q5V Qavk QbqO Qmi QcY0 QcXz QcY1 QxB.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yib6 {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 first ->Yao copied msg 152 first ->YaV copied bs tx msg fence first owns ->Yo4 copied bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ Yo4 warmed bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ (forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yo9 copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd6n copied last child first key bs tx msg fence first owns(fun s=>Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a)) (fun s=>Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(Yiaq copied mid h h bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yo9 s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yiaw s t child fee bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh2t s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh2t s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(Yes5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YesV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(Yes5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YesV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yib5 s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory area Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd6T s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(YesV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeEA s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybo s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yq q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybo s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yj s msg 152=Word(Yq w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yq q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(Yerz _ _(Yq q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
Definition Yib7 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yxf s YfI gate/\(forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended/\ Ya gate(strlit "msg")msg/\Yao gate msg 152 first/\ YaV gate bs tx msg fence first owns/\ evaluate(YfI,gate)=(YdK raised rv,ended) /\ ((raised=false/\Yd6q gate ended gate false rv/\ Ya2 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 gate bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)) \/exists end_arm key stop copied last,reached YfI gate Yla copied/\(forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\ evaluate(Yla,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaV copied bs tx msg fence first(Yai owns key stop) /\ Ya2 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 copied bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ Yao copied msg 152 first/\Ydq copied child msg/\Yd6q gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\ Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ Yo4 warmed bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ (forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem Yib8 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydq s child msg ->Ya2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yao s msg 152 first ->YaV s bs tx msg fence first owns ->evaluate(Yxf,s)=(YdK raised rv,t) ->Yib7 s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yib7.
change(evaluate(Yd2G,s)=(YdK raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2G s YfI gate/\ Ya gate(strlit "msg")msg/\Yl gate=Yl s/\ evaluate(YfI,gate)=(YdK raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd6K|eapply YK1]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya2 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya2(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YYV s gate bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame C)as Catalog.
assert(FirstGate:Yao gate msg 152 first).
{ change(Yao(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydq gate child msg).
{ change(Ydq(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YIm gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbJ _ _ _ _ At)as Domain.
pose proof(QT2.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yiaq gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yao copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YMg gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(YesT gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yao copied child 168 first).
{ split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yib6 copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YsO hp stop owns Al Room).
Qed.
Theorem Yib9 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YWu bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\ evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\ YWu bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)post/\ (forall a,YA tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YsO key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(Yiay bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)warmed ex eq_refl Catalog)as Before.
destruct(Yib4 input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YA tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh3C input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yhb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(Yiay bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
Theorem YibA input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YaL s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->Ygk s msg bs ->Ydq s child msg ->YgA s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yao s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaL,s)=(YdK raised rv,t) ->lower<=clock t ->exists post last YJF,reached YaL s Yxf post/\ evaluate(Yxf,post)=(YdK raised rv,last) /\Yl t=Yl last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJF/\ Ya2 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 post bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ Yao post msg 152 first/\Ydq post child msg/\ YaV post bs tx msg fence first owns/\ (YbD s msg ->YbD post msg) /\ (forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycm s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFg raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFI s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxf,call)=(YdK raised rv,end_))in R.
destruct(YFJ raised YaL s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yin(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcJ ptr 20 a ->exists b len,owns b len/\YA b len a).
{ intros a A;destruct(Yyk bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Yo4 ent bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)).
{ exact(YYV s ent bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yib4 input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yo9 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YYV ef post bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame Catalog)|].
assert(TxRecip:forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yh3C input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand(Yhb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YA tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ylg s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbJ _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:YbD s msg ->YbD post msg).
{ apply Yh2w;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtE child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YA.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YibB input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaL dispatch ->reached YaL dispatch Yxf post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaL,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yib7 post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaV ended bs tx msg fence first base/\ Yo4 ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ YLb post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycm dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaL dispatch YfZ s ->YaV s bs tx msg fence first base ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(YfZ,s)=(Some(panSem.Return rv),last) ->YaV ended bs tx msg fence first base/\ Yo4 ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ YLb s ended tx).
{ intros s At Tables Catalog Final.
destruct(YhbB area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaV(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YYV last ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh2u s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh2u s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(Yes4 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YTS start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YLc post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yib9 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YhbA area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YLb done_ tail tx).
{ intros a H0.
pose proof(YBW done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh2u done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(Yes4 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh2t done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(Yes5 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaV(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YBW tail bs tx msg fence first owns base Cover AfterTables).
+exact(YYV tail end_arm bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YLc post gate ended tx Fit TxGate(YLc gate copied ended tx Fit TxCopied(YLc copied warmed ended tx Fit TxWarm(YLc warmed done_ ended tx Fit TxDone(YLc done_ tail ended tx Fit TxTail(YLc tail end_arm ended tx Fit(YesX tail end_arm tx Frame)K1)))))).
Qed.
Theorem YibC input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YaL s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->Ygk s msg bs ->Ydq s child msg ->YgA s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yao s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaL,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YLb s t tx/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(YibA input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Post)))as Mp.
pose proof(Yib8 post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YibB input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_&BoundEnd&TxEnded).
split;[|exact BoundEnd].
refine(YLc s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QcY2.
Module QcY3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qez Qck Qwl Qj8 Qct QaD QcQ Qb7 Qbk Qat Qp8 QH2 QZ QT QU Qaw Qan QcJ Qah QaY QaK QQ Qxv Qac Qai QbC QbB QjH QFV QJ QaW Qab Qfn QhD QY QN Qar Qte Qau QG Qay QaT QbA Qa0 Qaz QpQ QDu QxB QcXz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YibD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y9h block,s)=(None,t) ->Ya2 t bs pl rows n bo arr tx log builder/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaJ else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaJ]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yao s base(record_offset row)(Yq r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybo s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybo s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YE4 kind)=Some(ValWord(Yq r))).
{ destruct block;cbn[kind base row]in*.
- exact(YDb s "bs" bs 72(Yq r)Bs Slot).
- exact(YDb s "ts" tx 8(Yq r)Ts Slot). }
change(evaluate(YE3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(YYV s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yq r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,owns b len/\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yyk bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yq r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YcyV en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(YYV last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(Yiar en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v(fun _ _=>False)area Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition YibE {F}(s:state 64 F):=Ya2 s bs pl rows count bo arr tx log builder/\ Yo4 s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma YibF {F}(s t:state 64 F):Yl t=Yl s ->YibE s ->YibE t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya2(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(YYV s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YibF.
Theorem YibG {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->YibE s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YibE en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YibE last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YibE t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->YibE x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y9h block,x)=(None,y) ->YibE y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YibD x y bs pl rows count bo arr tx log buf cell directory floor area block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybz;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(YaE(Yd5 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnA opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd2x _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqj _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaE(Y9h true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Yj6 _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YibH input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->YibE s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->YibE en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YibE t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YibG s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFp input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd5n input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- exact(Yiav input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YibI input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->YibE s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->YibE en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YibE t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwG in Run,Site,Witness.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YibH input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaE(If Yri YgK Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Yj6 _ _ _ _ End))as Result.
destruct(Yq3 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out YgK b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YgK Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yab _ _ _ D)as Base.
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(Yiaq b mid hp top bs pl rows count bo arr tx log buf cell directory floor area(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B)Hp Stop Al Span Domain Byte(fun a _ H=>Keep a H)Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
Local Abbreviation YsP:= (Yh guestFn_get_code).
Hypothesis KeyEarly:w2n(YD bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem YibJ input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->YibE s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->YibE en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YibE t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YibI input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsP,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(Yiau input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd D Out Full(proj1 Before)(proj2 Before)CodeRun)as Done.
pose proof(proj2(YeDg bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full(conj(proj1 Before)(YhYw _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yj6 _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ActiveAccountLookup.
End QcY3.
Module QcY4.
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
Import Qol QEz Qai5 QHz Qc0 QyB Qfn QavQ QavR QaY.
Import QavS Qp8 Qcb Qck Qat QaC QEw QbW Qa9 QtZ Qb7 QR2 QLC QQa QQ5 Qby QjD QdR QaX Qba QT2 QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QaK QZ QahZ QdT QbE QaiZ QtL QavT Qlz QcY3 QxB QcXz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Theorem YibK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yiu sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YlY ready/\ evaluate(YlY,ready)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yal bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya2 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeDW start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyP,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyP mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yh8 _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y9W input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6N start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(YoU input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yv0 input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTj true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(YhZO start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea M Base FreshSite U P ltac:(lia)Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeDk start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya2 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YibJ bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit BufFit ltac:(lia)KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YibF bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Before))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeDl input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yal bs tx)by(unfold Yal;lia).
destruct(YibF bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
Theorem YibL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yiu sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YhN wrapper/\ evaluate(YhN,wrapper)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yal bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya2 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc7 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yo4 wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\ Yao wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YibK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd5s YHh YlY YhN ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd5w start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcxX input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QT2.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(Yiaq ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(plan tx)Mr Group Catalog Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(Ycxc ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXG _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(YctR sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YmY _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZ4 start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QcY4.
Module QcY5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Base Classical.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import words alignment.
Import panLang.
Import Qck QaC QDf QbW Qat QZ QlZ QU Qaa Qah QT2 QaK QaX QaN QQ QjL Qgm QaI Qacg QoN QC7 Qfx QmW Qbt QDc Qxh Qac Qai QavX Q67 Qaf QJ Qab QxB QcXz Qdi Qfp QY QN QG Qek Qae Qbs Qba Qad Qt2 QDE QZF Qac0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YibM {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first area owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YaV t bs tx msg fence first owns/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YIw s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yo9 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Yiaq s t hp top bs pl rows n bo arr tx log buf cell directory floor area M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YibN input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yht s msg te ->YaV s bs tx msg fence first owns ->Ygk s msg bs ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycl s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yl t=Yl last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmR after frame/\Yj after frame 112=panSem.Word msg/\ Yht after msg te/\Ydq after frame msg/\Ygk after msg bs/\ Ya2 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ Yo4 after bs pl rows n bo arr tx log buf cell directory floor area/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yj after msg i=Yj s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(Yo9 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YBW s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeDv input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YQs s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y2B s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Keys;cbn;tauto).
pose proof(YibM s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first area owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yao s msg 152 first ->Yao after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact W|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YibO input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yht s msg te ->YaV s bs tx msg fence first owns ->Ygk s msg bs ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycl s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yl t=Yl last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmR after frame/\Yj after frame 112=panSem.Word msg/\ Yht after msg te/\Ydq after frame msg/\Ygk after msg bs/\ Ya2 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ Yo4 after bs pl rows n bo arr tx log buf cell directory floor area/\ (Yao s msg 152 first ->Yao after msg 152 first) /\ (forall i,i<=168 ->Yj after msg i=Yj s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YibN input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
Theorem YibP {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg ptr out area:mapped en ->Ya en(strlit "msg")msg ->Ypy en msg ->Yj en msg 24=Word ptr ->sourceBase<=w2n ptr ->Ya2 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo4 en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->exists entry mid frame hp stop,reached Ybe en Ycl entry/\evaluate(Ycl,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya entry(strlit "msg")msg/\table_heap_frame en entry hp stop/\ Ya2 entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yo4 entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(Yg9 _ _ _ _(proj1 YrR)_ _ _ _ _(reached_root Ybe en)Run)as(route&last&Path&Visit&_&RouteRun).
pose proof(Y60 _ _ _ _ _ Path)as Steps.
change(follows_route Ypg YhF en YdO route)in Steps.
destruct(YRG en route YdO msg ptr Code Msg Reg Cell Steps)as(_&Arg&Read&_).
destruct(ProofBatch0056.Qac0.Yd62 route last _ msg Arg(YJ _ _ Code _ _ Visit) (Ycyc route last msg ptr _ Arg Read Low RouteRun)RouteRun)as(entry&mid&packet&frame&_&At&Body&Frame&Message).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp&fp&sp&Arena&Ord&Fit).
destruct(YMB en route YdO hp fp sp Code Arena Ord Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac hp(n2w 96))in*.
assert(Hp:Yn en hp)by exact(proj1 Arena).
assert(Top:Yn entry stop)by(change(Yn(Yl entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(YbJ _ _ _ _ Full).
pose proof(QT2.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(Yl entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(YA6 key(Reflected key In)en route YdO hp fp sp Code Arena Ord Steps). }
pose proof(Yiaq en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area M G C Hp Top Align Bound Dom Byte(fun a _ H=>Words a H)Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QcY5.
Module QcY6.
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
Import QavT Qcb Qat Qqk QAf QaI QfF QcW Qfn Qb7 Qai Qab QU QN QT QJ QQ QG Qac QY Qah Qaw Qbs QbJ QtL QcY4 Qavy Qlz QxB QcY5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YibQ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:Yiu sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Ycl process ->FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->YdF process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YibL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJs start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfC val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YibP wrapper returned bs pl rows n bo arr owner log buf cell directory floor msg ptr packet(plan owner)Mw Message Region Field Lo G(YYV call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&_&Tables&Scan).
assert(en=process)by exact(YeEX sys en process(proj1(path_mapped _ _ _ _ M At)) (reached_trans _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct Tables as(_&_&_&_&_&_&_&_&_&T&_).
rewrite Ts in T;injection T as<-.
destruct Scan as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as<-.
exists h,parts,records,zones;auto.
Qed.
End QcY6.
Module QcY7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb7 Qat QT Qcb QbS Qn5 Qah Qb5P QQ QaI Qac Qai Qaf Qbo7 QJ Qab QcY2 Qfp QY QN QG QavU Qbs QXw QcY6 Qlz Qvc QcY5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YibR input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:Yiu sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->YdF x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(YeDp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycl process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof C as(_&_&_&_& (_&Account&_) &_).
pose proof(YibQ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _(YTl _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)Lim)as Tight.
destruct(YibO input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(plan tx)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs Tight Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YOO sys x after(YJ _ _(proj1 Mo)_ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(Yrf x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(Yrf after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
destruct Ca as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as<-.
exists h,parts,records,zones;auto.
Qed.
End QcY7.
Module QcY8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb7 QDf QbW Qat QZ QT QlZ Qcb Qaw QbS Qaa Qn5 Qah Qb5P QT2 QaK QQ QaI Qdj QAL Qac Qai Qhk QavY Qaf Qbo7 QJ QaW Qab Qaj QcY2 Qfp QY QN Qkk QG QavU Qae Qbs Qba QXw QcY7 Qlz Qfo Qvc QcY0 QcY5 Qmi Qdr.
Open Scope N_scope.
Lemma YibS {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yiu s(Yc0(fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(YhZN s bo arr pl rows n bs cell S hp dir H A)as(h&ps&rs&zs&D&B&I&Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(YEX s(YRr hp) (Yc0(fun _ _=>True)hp)ad _ _(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.
Lemma YibT {F}(s:state 64 F)dir tx area:YdF s dir(Yc0 area tx) ->YzB s dir(w2n tx).
Proof.
intros(h&ps&rs&zs&D&B&I&_);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YibU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:Yiu sys(Yc0 area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x Ya0 depth ->Yx depth=Yx x ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->YLb dispatch ended transaction/\ (forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->YdF ended directory(Yc0 area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(YeDp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycl process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(YeDx input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YOO sys x after(YJ _ _(proj1 Mo)_ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(Yrf x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(Yrf after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
pose proof Ca as(_&_&_&_& (_&Ac&_) &_).
pose proof(YibR input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory(Yc0 area)SeedArea D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _(YTl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca)Lim)as Tight.
pose proof(Yrf after)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgA dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(YuR start after depth dispatch lower child _ M(Yab _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YtE child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
pose proof Wa as(hp0&old&fresh&warm&Ptr&Ali&Hi&_).
assert(Top:Yn depth hp0)by(unfold Yn;now rewrite Globals).
pose proof(YbJ _ _ _ _ Depth)as Domain.
pose proof(QT2.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(YibM after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yc0 area tx)owns Cover Ma Wa Tight Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yaf false))Globals))as Kept.
destruct(Yiay bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)depth dispatch DispatchFrame Kept)as(WarmE&Bound).
assert(Ready:Ygk dispatch msg bs).
{ change(Ygk(Yl dispatch)msg bs);rewrite DispatchFrame;change(Ygk depth msg bs).
unfold Ygk,Yj in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite DispatchFrame;change(Ydq depth child msg).
unfold Ydq,Yj in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:Yao dispatch msg 152 first).
{ change(Yao(Yl dispatch)msg 152 first);rewrite DispatchFrame.
change(Yao depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold Yj in F'|-*;now rewrite Mem]. }
destruct(YibC area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)De Dl Ready WarmHandle SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep&h&endParts&endRecords&endZones&Dir&_&_&_&_&_&Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as<-.
exists h,endParts,endRecords,endZones;auto.
Qed.
Theorem YibV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x Ya0 depth ->Yx depth=Yx x ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->YLb dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(YibU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v _(YibS sys bo arr pl rows n bs cell S)D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End QcY8.
Module QcY9.
Import Q8b QA8 Qqx.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QbmO FrameIterationWork Qa5 Qc4 Qbr QaR QaI QJ QcX4 Qfp QN.
Import QhE Qab Qpr Qau Qm9 QcXv Qt4 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q75.
  End QcY9.
Module QcYA.
Import Qn6.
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
Import QaC QfR QcC Qb4m Qb3 Qt4 Qat Qdw QUM QAx Qa5 QaE Qbr QaR QQ QaI QJ Qab QeG Qb9A QhE Qgw QcSU Qgz Qn6 QN Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YibW {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->YbV bs tx log bo arr floor ->Yaw x ->YfX bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(epilogue_call,x)=(None,ep) ->Yaw ep/\Ykj ep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycc x ep bs tx msg fence first/\ YkO x ep/\YJK x ep log/\ exists ws item,Yaz x ws item/\Yaz ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
pose proof State as(_&_&_&_& (hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits) &_).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:Yaw ep/\YkO x ep/\YJK x ep log/\Ycc x ep bs tx msg fence first).
{ destruct Parts as(Callee&High&Groups&Pass).
destruct(YiMy x ep bs pl rows n bo arr tx log buf msg fence first frames M(proj1 Bounds)Low Run High Groups Pass H)as(A&B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(YeXo x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ split;[exact(Ycb x ep Eq Links)|].
exact(conj(Ynk x ep Eq)(conj(pass_frame x ep log Eq)(Ya3 x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
destruct(YME e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycb x e Fe Links)Bounds(YeXi x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&LastLinks&High&Move&Groups).
split;[exact(Ycb last ep Fl LastLinks)|].
split;[|split].
- exact(Yps x e ep(Ynk x e Fe)(Yps e last ep High(Ynk last ep Fl))).
- apply(YerH x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold Yn in*;rewrite(f_equal(@globals 64 F)Fe:globals e=globals x)in P;exact P) (YerE x e log b len extra Fe G))as(Next&Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal(@memory 64 F)Fe:memory e=memory x)].
- exact(Yfa x e ep _ _ _ _ _(Ya3 x e _ _ _ _ _ Fe) (Yfa e last ep _ _ _ _ _ Move(Ya3 last ep _ _ _ _ _ Fl))).
Qed.
Import HostMemory.
End QcYA.
Module QcYB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qdi Qau Qae Qcy.
Open Scope N_scope.
  Lemma YibX {F}(s:state 64 F)bs tx msg fence first other top(base extra:word 64->N->Prop):YaV s bs tx msg fence first base ->YaV s bs tx msg other top extra ->YaV s bs tx msg fence first(fun b len=>base b len \/extra b len).
Proof.
intros(h&os&fs&ws&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&R&W&Group&ND&Bounds) (hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wr&G&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->YaC s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->YaC s hp r)by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Yvp s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Yvp s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Yvp s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k[X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len[X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End QcYB.
Module QcYC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoh Qhb QZ Qag Qcc Q12 Qaci QacQ Qaa Qao QRa QQ Qai Qhk Qaf QJ Qdi QY QN Qau QG QnX Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YibY {F}(s t:state 64 F)tx bs world item:YbY s tx world item ->Ych s world bs ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->YbY t tx world item/\Ych t world bs.
Proof.
intros C(lo&hi&Min&Forest)Low D B W Keep.
split;[exact(YzS s t tx tx world item C(N.le_refl _)D B W Keep)|].
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct C as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Lemma YibZ {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv world item:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=panSem.Word msg ->reached YaL en YfZ s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->YbY s tx world item ->Ych s world bs ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\YbY t tx world item/\Ych t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(Yd71 start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YibY s t tx bs world item C Place ltac:(lia)D Byte _ _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (YfZ,s) (YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))ltac:(vm_compute;reflexivity)_ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(YTS start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia)_ _ Run Time);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcYC.
Module QcYD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qmq Qhb QT Qaa QbL QaG Qah Qhz QbK QXv QQ QaI QC7 Qac Qai Qbo5 Qee Q67 QJ Qab QcYC Qdi Qbnt Qcf QY QN QG Qf0 Qae Qcx.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Theorem Yiba input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YE s child ->YaV s bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log builder fence first) ->Yko s child ->Ych s ws bs ->YbY s tx ws item ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Yce s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\ YaV head bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log builder fence first) /\ YbY head tx ws item/\Ych head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:Yc7 s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YBW s bs tx msg fence first owns(YS bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W)Own). }
destruct(Yd8P input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first D Prior Saved Site Time Active Tables Run)as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(YYg input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YE en child)by(unfold YE;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:Yko en child)by(change(Yko(Yl en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Ygyk en mid child rec rv tx ws item M Empty Ev Rec Frame Floor Gap Q Bound(YgyR s en tx ws item Start Cache)Body)as(Cached&_&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|split;[exact Drive|split;[exact End|]]]]].
change(YaV(Yl head)bs tx msg fence first owns/\ YbY(Yl head)tx ws item/\Ych(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yn en hp)by(unfold Yn;rewrite Gl;exact Hp).
split.
- destruct(Yd8N en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaV mid bs tx msg fence first owns).
apply(YIw en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yn;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yo in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ych en ws bs)by(change(Ych(Yl en)ws bs);now rewrite Start).
pose proof(YgyR s en tx ws item Start Cache)as Ce.
refine(proj2(YibY en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End QcYD.
Module QcYE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qmq QcC Qjn Qhb Qat QZ QQm Qa9 Qb8 Qdi Qar Qau Qay Qcy Qcx.
Open Scope N_scope.
Lemma Yibb {F}(head:state 64 F)world item kb bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in let s:=Yc8 head in YaV head bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log builder fence first) ->YbY head tx world item ->Ych head world bs ->sourceBase<=w2n world ->w2n kb+32<=w2n world ->Yal bs tx -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YbQ s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small(Lo&Hi)Gap.
assert(Post:YaV s bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log builder fence first)).
{ exact(Yd3W head s bs pl rows n bo arr tx log builder msg fence first _(fun _ _ W=>or_introl W)Group eq_refl eq_refl eq_refl). }
pose proof Post as(h&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
pose proof Cache as(_& (_&Slot) &_&Room&R).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(YP5 s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(YiR head s tx h world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Yue head tx item b len(YaQ _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready&Apart).
exact(conj(YaQ _ _ _ Ready)Apart).
Qed.
End QcYE.
Module QcYF.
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
Import QbM Qmq Qhb Q8L Qat Qy9 QbR QaE Qa9 Qb8 QeG Qgz QcTP QcYE Qdi Qb4 Qar Qau Qay Qcx.
Open Scope N_scope.
Import ListNotations.
Theorem Yibc {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:let s:=Yc8 head in Yn2 s ->YIT head ->YaV head bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YbY head tx world item ->Ych head world bs ->sourceBase<=w2n world ->Yal bs tx -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->Yt4 bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaI s ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(Yibb head world item(n2w 0)bs pl rows n bo arr tx log buf msg fence first Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)Order Gap)as Prefix.
refine(YiPs head bs pl rows n bo arr tx log buf msg fence first world item(n2w 0)address Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(Ydn head tx item b len(proj2(proj2(proj2(proj2 Cache))))Seg)).
- exact Place.
Qed.
End QcYF.
Module QcYG.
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
Import Qmq Qhb QoD Q8L Qat QZ QbR QaG QaE QaI Qa9 Qb8 Qai Qee QJ Qab QeG QcYD Qgz QcYF Qdi Qcf Qb4 QN Q9t Qar Qau QG Qcx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yibd input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YE s child ->YaV s bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->Yko s child ->Ych s ws bs ->YbY s tx ws item ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->sourceBase<=w2n ws ->Yal bs tx ->Yt4 bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->exists head last out,reached Yce s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\ YbY head tx ws item/\ forall address,YGw head tx log address ->Yn2(Yc8 head) ->YIT head ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(Yiba input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item D Prior Saved Site Time Active Own Quiet Place Cache Run)as(en&mid&rv&head&last&out&Entry&Body&Driver&Drive&End&Group&Cached&Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yeth bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _ Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(Yibc head bs pl rows n bo arr tx log buf msg fence first ws item address Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Yc8 head)eq_refl Live)ev rec tail Chain).
Qed.
End QcYG.
Module Q5p.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Qmq Qjn Qdi QaL QaQ QzN Qae Qcy.
Open Scope N_scope.
  Lemma Yibe {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->YZ s bs tx msg fence first owns ->YaV s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->Ybj s hp r).
{ intros r I;exact(YaQ s hp r(proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->Ybj s hp r)by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Ytw s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Ytw s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Ytw s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.
Lemma Yibf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->YbQ s world item kb bs pl rows n bo arr tx log builder msg fence first ->YaV s bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(Yibe s bs pl rows n bo arr tx log builder msg fence first _ Active(YFS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Q5p.
Module QcYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez Qct QcC Qoh Qhb Qat QZ Qag QU QcJ QQ QH9 QbC Qab QN Qar Qau QnX Qlr QaT Qae QbA Qa0 Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qqa Qbk QT.
Definition Yibg {F}(s t:state 64 F):=evaluate(Yd5 8 "addr",s)=(None,t) \/exists ret,evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).
  Definition Yibh(bs addr:word 64)(extra:word 64->N->Prop):= (96<=w2n addr/\w2n addr+20<=w2n bs) \/ (w2n addr+20<=dimword 64/\ forall x,YcJ addr 20 x ->exists b l,extra b l/\YA b l x).
Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdC(Ybz bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions:= (fun b k=>regular b k \/extra b k).
Local Abbreviation layout:= (YcH bs pl rows n bo arr tx log buf).
Lemma Yibi(s:state 64 F):layout extra s ->layout all_regions s.
Proof.
intros(G&Fit&Apart);split;[exact G|split].
- destruct G as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bound).
intros hp H b k[R|X];[|exact(Fit hp H b k X)].
unfold Yn in H;rewrite P in H;injection H as<-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l[R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.
Lemma Yibj(s t:state 64 F)addr:mapped s ->layout extra s ->Yibh bs addr extra ->Ya s(strlit "addr")addr ->Yibg s t ->layout extra t/\Ycd all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Site:exists(block:bool)row tab en fin rv,List.In row(if block then block_rows++[YaJ]else tx_rows) /\ record_key_size row=20/\Yj s(if block then bs else tx)(record_offset row)=Word tab/\ Ya en(strlit "t")tab/\Ya en(strlit "key")addr/\Ya en(strlit "value")(n2w 1) /\ Yl en=Yl s/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\ Yl t=Yl fin).
{ destruct Run as[TxRun|(ret&BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr TxRun)as(en&fin&rv&E).
exists false,row,(Yq item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)Bs Slot BlockRun)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
exists true,YaJ,(Yq item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block&row&tab&en&fin&rv&Member&Width&Slot&T&K&V&Entry&Body&Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(Yl en));rewrite Entry;exact(Yibi s Layout). }
assert(Se:Yj en(if block then bs else tx)(record_offset row)=Word tab)by(change(Yj(Yl en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,YcJ addr 20 x ->exists b l,all_regions b l/\YA b l x).
{ intros x Q;destruct Query as[(Low&High)|(_&Extra)].
2:{ destruct(Extra x Q)as(b&l&R&C);exists b,l;exact(conj(or_intror R)C). }
destruct(Yyk bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b&l&R&C).
exists b,l;exact(conj(or_introl R)C). }
destruct(YeXp bs pl rows n bo arr tx log buf all_regions en fin block row tab addr(n2w 1)rv Ge Member Se Me T K V ltac:(rewrite Width;lia)ltac:(rewrite Width;exact Cover)Body)as(Done&Words).
- split.
+change(layout extra(Yl t));rewrite Exit.
destruct Done as(G&Range&Away);split;[exact G|split].
*intros h P b l X;exact(Range h P b l(or_intror X)).
*intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.
Lemma Yibk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr(extra:word 64->N->Prop): (forall b len,Yop ws item b len ->extra b len) ->mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->YbY s tx ws item ->Ych s ws bs ->Yibh bs addr extra ->Ya s(strlit "addr")addr ->Yibg s t ->YcH bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ych t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(Yibj bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next&Keep).
assert(Keys:memaddrs t=memaddrs s/\be t=be s/\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret&R)];destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_);refine(conj D(conj B _)).
- exact(Yap _ _(proj1 decoder_keeps_ws)(Yd5 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R).
- exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R). }
destruct Keys as(Dom&Byte&Gl).
split;[exact Next|split].
- refine(YiR s t tx tx ws item Cache(N.le_refl _)Gl Dom Byte _).
+intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;right;right;right;right;right;split;reflexivity.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcYH.
Module QZp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qck QaC QcC Qjn Qoh Qhb QZ QRa Qey Qar Qau Qae Qbs Qcx.
Open Scope N_scope.
Lemma Yibl {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Ya2 s bs pl rows n bo arr tx log builder.
Proof.
intros(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.
Lemma Yibm {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame x y hp stop ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->YbQ y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C[H Ptr Al Bounds Bs Ts D B Keep]Ws.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(YiR x y hp stop ws item Ready(proj1 Bounds)Ws D B _).
intros base len a R W;apply Keep.
pose proof(YlB x hp ws item Low Ready base len R);unfold YA in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YrP x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(YtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
Lemma placed_cache_frame {F}(s t:state 64 F)hp stop tx bs ws item:table_heap_frame s t hp stop ->w2n tx<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YbY s tx ws item ->Ych s ws bs ->w2n bs<=w2n tx ->YbY t tx ws item/\Ych t ws bs.
Proof.
intros[H Ptr Al Bounds Bs Ts D B Keep]Limit W Ready(lo&hi&Min&Forest)Low.
split.
- refine(YzS s t tx tx ws item Ready(N.le_refl _)D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct Ready as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QZp.
Module QcYI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Qat QH9 QZp Qdi Qau Qae Qcy.
Open Scope N_scope.
  Lemma Yibn {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop): (forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->YaV s bs tx msg fence first owns ->YcH bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl(hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
set(regular:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Group:Yd1 s hp regular((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(Yibl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+intros h H b len O;unfold Yn in H;rewrite Ptr in H;injection H as<-;exact(Bounds b len O).
+intros h os fs H O F' Other r I b k c len X.
assert(Sub:Yd1 s hp regular(old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(YqQ s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _(or_introl I)))b k c len X).
Qed.
End QcYI.
Module QcYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhH QcC Qoh Qhb QZ QT Qag QQ QH9 Q47 QcYH QN Qar Qau QnX Qay Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma Yibo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv(extra:word 64->N->Prop): (forall b len,Yop ws item b len ->extra b len) ->let key:=YD bs in mapped s ->YcH bs pl rows n bo arr tx log buf extra s ->YbY s tx ws item ->Ych s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->YcH bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ych t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(Yibi bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(YekS bs pl rows n bo arr tx log buf _ s t rv M Full(or_introl(active_key_region bs pl rows n bo arr tx log _))K Low High Run)as(Done&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct Done as(G&Range&Away);split;[exact G|split].
+intros h P b l X;exact(Range h P b l(or_intror X)).
+intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+refine(YiR s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
*left;left;right;right;right;right;right;split;reflexivity.
*unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
*fold key;lia.
Qed.
End QcYJ.
Module QcYK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJB QcC Qoh Qhb QcQ Qat QZ QT Qag QQm Qm0 QH9 QJh Qai Qaf QJ Qb0 Qcr QY QN Qau QG QnX Qcy Qg5 Qhu Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yibp input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item(extra:word 64->N->Prop): (forall b len,Yop ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->Ya5 start ws ->YbY s tx ws item ->Ych s ws bs ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcH bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ych t ws bs.
Proof.
intros Incl D start Sys At U P Layout(Sp&_&_&nib&K&Low)Cache Place Run Cut.
pose proof Layout as((hp&old&fresh&Ptr&Al&Hi&BT&TH&_) &Bounds&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Site)as C.
pose proof(eq_trans(Yj3 input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(YkD s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia)ltac:(lia)U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct(YhV after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
pose proof(Yd5o input ctxt s0 k sys s t lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)rv D Sys At U P(proj1 Layout)ltac:(lia)Run Cut)as Group.
refine(Y1N s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia)Dom Byte _).
intros;apply Keep;lia.
- split.
+refine(YiR s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J[L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_&_&Bound).
apply Keep;[|lia]. destruct J as[(-> &_)|Seg];[lia|].
pose proof(Yue s tx item b len(YaQ _ _ _ Ready)Seg);lia.
+exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QcYK.
Module QcYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcC Qhb QcQ QT QU Qah QQ QH9 Qac Qai QjH QJ QaW Qb0 Qab QcYH QcYK QY QN QG Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yibq input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv(extra:word 64->N->Prop): (forall b len,Yop ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra st ->Ya5 start ws ->YbY st tx ws item ->Ych st ws bs ->Ya st(strlit "addr")target ->Yibh bs target extra ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcH bs pl rows n bo arr tx log buf extra last/\ YbY last tx ws item/\Ych last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf extra u/\ YbY u tx ws item/\Ych u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(Yqj _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Packet(Yl last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(Yl en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct MarkG as(L&C&B).
pose proof(Yibk en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key(or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(Yl before));rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw&Cw&Bw).
change(Packet(Yl last));rewrite Exit.
exact(Yibp input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl D Sys(reached_trans _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End QcYL.
Module QcYM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qez Qck QhN QcC Qoh Qhb Qat QZ QT Qag QA5 QU Qaw QD5 Qah Qce QRa QQ QQb QH9 QJh Qac Qai Qdh QJ QaW Qb0 Qab QcYJ QcYL QcYH Qbl Qbnu QY QN Qau QG QnX Qay Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yibr input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(extra:word 64->N->Prop): (forall b len,Yop world item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->Ya5 start world ->YbY ex tx world item ->Ych ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YcH bs pl rows n bo arr tx log buf extra ex ->Ya ex(strlit "addr")target ->Yibh bs target extra ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YcH bs pl rows n bo arr tx log buf extra ef/\ YbY ef tx world item/\Ych ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yab _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(YctP _ _ _ _ target ev(reached_root _ ex)(proj1 Mex)KeyEx Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>YcH bs pl rows n bo arr tx log buf extra u/\ YbY u tx world item/\Ych u world bs).
assert(Step:forall x y,mapped x ->Packet x ->Ya x(strlit "addr")target ->evaluate(Yd5 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx(L&C&Q)A R.
exact(Yibk x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A(or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(Yl mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(YI _ _ _ _ Mark Mm)as Ma.
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(YyX _ _ after result target value AfterAt(proj1 Ma)AddrA After)as[Hit|(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final)].
- change(Packet(Yl result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(Yl second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout&Ready&Place).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(Yl result));rewrite Final.
exact(Yibq input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl D At(reached_trans _ _ _ _ _ _ SiteEx St)U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr&Cr&Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2&old2&fresh2&Ptr2&Al2&Hi2&Fit2&TFit2&B2&_).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next&Hn&Span2&Ts2&Dom&Byte&Keep).
pose proof(reached_trans _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(reached_trans _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(YZX start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1 Ms)eq_refl SiteM)). }
assert(Gl:Ya2 lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ apply(Yd2z result lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(YmX input ctxt s0 k sys _ lookup D At SiteM)as(owner2&B3&Buf).
pose proof Gl as(h3&o3&f3&_&_&_&_&_&BG&_);rewrite BG in B3;injection B3 as<-.
pose proof(Y1N result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn(proj1 Span2)Dom Byte(fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer SiteM)).
rewrite(Yap _ _(proj1 decoder_keeps_ws) (YnA(Yh guestFn_get_account_optional),after) (proj1 Ma)ltac:(vm_compute;reflexivity)_ result After).
symmetry;exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer(reached_trans _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:YbY lookup tx world item).
{ refine(YzS result lookup tx tx world item Cr(N.le_refl _)Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:Ych lookup world bs).
{ destruct Pr as(lo&hi&Min&Forest).
pose proof Forest as(tab0&_&_&_&_&Eq&End&_).
pose proof Cr as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD result lookup world bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia. }
pose proof(Yibo lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl(path_mapped _ _ _ _ M CodeAt)Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(Yl ef));rewrite Ef;exact Fin.
Qed.
Theorem Yibs input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n tx ->Ya5 start world ->YbY ex tx world item ->Ych ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YcH bs pl rows n bo arr tx log buf(Yop world item)ex ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YcH bs pl rows n bo arr tx log buf(Yop world item)ef/\ YbY ef tx world item/\Ych ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(Yibr input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(Yop world item) (fun _ _ H=>H)D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key(or_introl(conj Low High))Call).
Qed.
End QcYM.
Module QcYN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qct Qmq Qhb Qat QT QU QZf Q5R Qan Qa9 Qai Qhk QJ QaW Qb0 QaC QcC QcYH QcYI QcYM Qdi QY QN Qar Qau QG Qay QbA Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yibt input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) -> (forall b len,Yop world item b len ->owns b len) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yal bs tx ->w2n YG<=w2n bs ->Ya5 start world ->YbY ex tx world item ->Ych ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YaV ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory ef a=memory ex a) /\ YbY ef tx world item/\Ych ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(Yd7c input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(Yibn ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(Yibr input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.
Theorem Yibu input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let owns:=Ynh world item bs pl rows n bo arr tx log builder fence first in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yal bs tx ->w2n YG<=w2n bs ->Ya5 start world ->YbY ex tx world item ->Ych ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YaV ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory ef a=memory ex a) /\ YbY ef tx world item/\Ych ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a).
{ intros a A.
destruct(Yyk bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(Yibt input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcYN.
Module QcYO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import Qmq Qhb Qat QT QU QY5 QacR QbS Qan Qah QQ Qa9 Qac Qai Qhk QacG QJ Qb0 Qab QcYN Qdi QY QN Qau QG QEv Qay Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem Yibv input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let builder:=BuilderKeyBuffer buf in let base:=Ynh world item bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start world ->YbY warmed tx world item ->Ych warmed world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\ YaV post bs tx msg fence first owns/\YbY post tx world item/\Ych post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yibt input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcYO.
Module QcYP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qmq Qhb QDf Qat QZ QT Qag Qcc QlZ QU QZf Qoo QEj Qcl Q7l Qan Qaa Qao Qah QaK QQ Qa9 Qac Qai QkV Qhk Qaf QJ Qb0 Qab QcYN Qdi QNC QY QN Qar Qkk Qau QG Qay Qo4 QNP Qcx.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Theorem Yibw input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->let builder:=BuilderKeyBuffer buf in let owns:=Ynh world item bs pl rows n bo arr tx log builder fence first in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start world ->YbY en tx world item ->Ych en world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YaV en bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->exists gate z,reached YaL en YfI gate/\ evaluate(YfI,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z/\ Ydq gate child msg/\YaV gate bs tx msg fence first owns/\ YbY gate tx world item/\Ych gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaV ex bs tx msg fence first owns)by(change(YaV(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbY ex tx world item)by(change(YbY(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ych ex world bs)by(change(Ych(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(Yibu input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaV(Yl gate)bs tx msg fence first owns/\ YbY(Yl gate)tx world item/\Ych(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcYP.
Module QcYQ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qct QZ QU QY5 Qxi QacK Qaa Qao QaK QQ QacH QJ Qab Qdi QN Qar Qacm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Theorem Yibx {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->YA b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6R fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd6n copied last child tab key bs tx msg fence first owns P P M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(Yd7u u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)as(_&_&Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End QcYQ.
Module QcYR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qmq QcC Qoh Qhb Qat QZ Qag QlZ QU QacB QY5 QacR Qxi QbS Qao Qbj QaK QQ Qac Qbn QbC QJ Qab QcYQ Qdi QNC QY QN Qar Qau QnX Qae Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yiby {F}(gate copied last:state 64 F)child bs pl rows n bo arr tx log buf msg fence first world item key stop:let base:=Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base key stop in mapped gate ->YH child ->YaV gate bs tx msg fence first base ->Ydq gate child msg ->YbY gate tx world item ->Ych gate world bs ->reached YfI gate Yla copied ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yd6Z gate copied key stop ->YaV copied bs tx msg fence first owns ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ YbY warmed tx world item/\Ych warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(Yibx copied last child tab key bs tx msg fence first owns Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(reached_trans _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp&_&Keep).
destruct Group as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Both:forall b len a,base b len ->YA b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold YA in C;lia. }
split.
- refine(YiR gate warmed tx tx world item Cache(N.le_refl _)_(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site)_).
+exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)YfI gate _ warmed(proj1 Mg)ltac:(vm_compute;reflexivity)Site)).
+intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_& (_&SlotW) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(t&_&_&_&_&E&End&_).
unfold Yj in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(YrD gate warmed world bs lo hi(Yq item)Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcYR.
Module QcYS.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qmq Qhb QDf Qat QT Qag Qcc QlZ QacO Qaw QbS QacL Qan Qaa Qao Qah QaK QQ Qa9 Qac Qai QkV Qhk Q67 Qaf QacG QJ QaW Qb0 Qab QcYC QcYO QcYP QcYR Qdi QY QN Qkk Qau QG QnX Qay Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yibz input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->let builder:=BuilderKeyBuffer buf in let owns:=Ynh world item bs pl rows n bo arr tx log builder fence first in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start world ->YbY en tx world item ->Ych en world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YaV en bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->YaV ended bs tx msg fence first owns/\YbY ended tx world item/\Ych ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(Yibw input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaV(Yl ended)bs tx msg fence first base/\ YbY(Yl ended)tx world item/\Ych(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YIm gate end_ false rv bs tx msg fence first base Mg G Ret)as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YibZ start en gate end_ lower child bs tx msg fence first base rv world item M(Yab _ _ _ D)U P Root Ev Cells Fr Field(reached_trans _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(Yiby gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yibv input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yai base key stop).
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yo in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yo in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yo6,post) (YJ _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YibY post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(YibZ start en arm end_ lower child bs tx msg fence first base rv world item M(Yab _ _ _ D)U P Root Ev Cells Fr Field(reached_trans _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaV(Yl arm)bs tx msg fence first base);rewrite E.
exact(YBW z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbY(Yl arm)tx world item);now rewrite E.
+change(Ych(Yl arm)world bs);now rewrite E.
Qed.
End QcYS.
Module QcYT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Qmq Qjn Qhb QDf QZ QlZ QxD Qbj QEK QaK QQ QaI Qdj Qfx QmW Qac Qbn QkV Qhk QJ Qab Qaj QZp Q5p Qdi Qfp QY QN Qae Qbs Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yic0 {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item kb:mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->YbY s tx ws item ->Ych s ws bs ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YCV false s s t(ValWord child) \/exists raised dispatch ended finish rv,reached YaA s YaL dispatch/\ evaluate(YaL,dispatch)=(YdK raised rv,ended) /\ (YCV raised s finish t(ValWord child) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\ Yl finish=Yl ended/\ YbY dispatch tx ws item/\Ych dispatch ws bs/\ YbQ dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YaV dispatch bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log builder fence first) /\ Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first/\ Ygk dispatch msg bs/\Ydq dispatch child msg/\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\ Yao dispatch child 112 msg/\ exists depth,reached YaA s preparation s/\ reached preparation s Ya0 depth/\Yx depth=Yx s/\ reached Ya0 depth YaL dispatch/\ Yx dispatch=Yx s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(Yd7e s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Record);[lia|reflexivity]).
destruct(YRl raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Ready&Pl).
pose proof(Yibm s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(YDl s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(Yibf dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold Ygk,Yj in*;now rewrite Data|split].
- unfold Ydq,Yj in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yx;now rewrite Data,G.
Qed.
End QcYT.
Module QcYU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaC Qmq Qjn Qhb QDf Qat QZ QT Qcc QlZ Qaw Qan Qaa Qbj Qah QEK QQ QaI Qa9 Qfx QAL QmW Qac Qai Qbn QJ Qb0 Qab QcYC Q5p QcYS QcYT Qdi Qfp QY QN Qkk Qau QG Qay Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent Yi.
Theorem Yic1 input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first in Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start ws ->YbY s tx ws item ->Ych s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YCV true s finish t(ValWord child)) \/exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YaV post bs tx msg fence first owns/\YbY post tx ws item/\Ych post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->YaV finish bs tx msg fence first owns ->YbY finish tx ws item ->Ych finish ws bs ->YCV false s finish t(ValWord child) ->exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YaV post bs tx msg fence first owns/\YbY post tx ws item/\Ych post ws bs).
{ intros finish Domain Byte G C Pl(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(Yd3W finish post bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YibY finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(Yic0 s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &Data&Cached&Pl&_&Own&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl(Yibf s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycm dispatch child _ Md Record); [lia|reflexivity|lia|reflexivity]. }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:YgA dispatch(child+n2w 168)%w).
{ apply(YuR start s depth dispatch lower child _ M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
destruct(Yibz input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G&C&Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
refine(Ready finish _ _ _ _ _ Exit).
+change(memaddrs(Yl finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+change(be(Yl finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+change(YaV(Yl finish)bs tx msg fence first owns);now rewrite Data.
+change(YbY(Yl finish)tx ws item);now rewrite Data.
+change(Ych(Yl finish)ws bs);now rewrite Data.
Qed.
End QcYU.
Module QcYV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaC Qmq Qjn Qhb Qcz QDf Qat QjN QZ QT QlZ Qan Qaa Qbj QEK QaN QaI QxX Qa9 QC7 QTe Qfx QmW Qai QhF Qaf QJ Qb0 Qab QcYC QcYU Qdi Qcf Qfp Qhx QY QN Qau QVx QG Qay Qae Qba Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yic2 input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first in Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start ws ->YbY s tx ws item ->Ych s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YCV true s finish t(ValWord child)) \/exists u fin,reached YaA s Yce u/\ evaluate(Yce,u)=(Some(panSem.Return(ValWord child)),fin) /\Yl t=Yl fin/\ YaV u bs tx msg fence first owns/\YbY u tx ws item/\Ych u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(Yic1 input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)as[Fail|(post&Ready&Done&Tables&Cached&Pl)].
- now left.
- right.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin&Path&Launch&_&End).
destruct(Ykm _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybdc start post C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd80 input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMz en post(YJ _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfM _ _ _ _ _ Path)as(last&Snap&Data).
destruct(YV0 post last rec(YJ _ _ C _ _ Site)Key Snap)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yo in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia. }
pose proof(YPy _ _ _ _ _ Path _ _(reached_root prepared post))as PathU.
pose proof(YbJ _ _ _ _ PathU)as Dom.
pose proof(Qbj.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+refine(YIw post u bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
*unfold Yn;now rewrite Gl.
*now rewrite Gl.
*now rewrite Gl.
+refine(YibY post u tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
*now rewrite Gl.
*intros;apply Words;lia.
Qed.
End QcYV.
Module QcYW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC QcC Qat QZ QQm QaK Qey QH9 QN Qar Qau Qcy Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma Yic3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:Yc7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YcH bs pl rows n bo arr tx log buf(Yop ws item)s ->Yao s msg 152 first ->Yao s msg 160 ak ->w2n first+88<=w2n ak ->sourceBase<=w2n ws ->YbY s tx ws item ->exists hp old fresh warm,YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ (forall r,List.In r((old++fresh)++warm) ->Yau(Yop ws item)r).
Proof.
intros Active(_&_&Away) (_&A) (_&K)Gap Base Cache.
destruct Active as(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R&Clear).
exact(conj(YaQ s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+refine(Away hp old fresh H Bl Tr _ r Old).
split.
*intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
*intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+assert(Higher:w2n first<=w2n(Yq r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(Yj s msg 152=panSem.Word(Yq u))in E.
change(Yj s msg 160=panSem.Word(Yq v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite<-Eq;lia|rewrite<-Eq';lia]. }
intros b k c len J Seg.
pose proof(YlB s tx ws item Base Cache b k J)as(_&_&Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_intror New))))as R.
pose proof(Yue s hp r c len(YaQ s hp r R)Seg).
unfold YU;lia.
Qed.
End QcYW.
Module QcYX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcC Qhb Qat QT Qcb Qaw Qb11 Qah QaE QQ QH9 Qai Qc0 QJ Qb0 Qvq QeF QN Qar Qau QG Qay Qcx Qae QjB QRa Qaf Qab Qag Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Theorem Yic4 input ctxt s0 k sys m lower bs bo arr pl rows n cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->evaluate(Qc0.fresh_tx_call,sys)=(None,m) ->exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY m tx world item/\Ych m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcH bs pl rows n bo arr tx log buf(Yop world item)m.
Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B&_&_&Low&End&_) &_& (hp&log&buf&items&r&H&J&Kb&Al&AB&Space&Bind&Group&Unique&Bounds&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yecq start sys m lower bs pl rows n bo arr log(BuilderKeyBuffer buf)M Base Site U P Time Fresh ltac:(lia)B(ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx&Active).
exists tx,log,buf;split.
{ pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(Ytq start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_).
unfold Yn in H,Hv;rewrite H in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
destruct Cat as(_&_&_&hh&dir&parts&records&zones&kb&floor&_&_&_&_&_&Span&_);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh(YiaR input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache)Active)as(world&item&Work&Ready&Place&Gap&Layout).
exists world,item;refine(conj Work(conj _(conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K&J0&A&_);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys Qc0.fresh_tx_call M Base eq_refl Site)as(h&Ptr&Low0&High0&Align).
destruct(Ytq start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_&Dom&Byte&Words).
pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
unfold Yn in Hv;rewrite Ptr in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(YzS m sys tx tx world item Ready(N.le_refl _) (eq_sym Dom)(eq_sym Byte)_ _).
- symmetry;exact(Yap _ _(proj1 YiaP)(Qc0.fresh_tx_call,sys) (YJ _ _(proj1 M)_ _ Site)(proj2 YiaP)_ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End QcYX.
Module QcYY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qhb QT QU Qcb Qaw QN1 Qah QaE QHz QQ QH9 Qac Qai Qc0 QJ QjD Qb0 QeF QcYM QcYX Qbl QN Qar Qau QG Qay Qo4 Qr3 Qsa Qcx QcC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yic5 input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->lower<=clock ef ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->evaluate(Qc0.fresh_tx_call,sys)=(None,mid) ->QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->reached(Yh guestFn_process_unchecked_system_transaction)sys Y6x mid ->exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY(set_var(strlit "code")ev(set_locals(locals mid)ef))tx world item/\Ych(set_var(strlit "code")ev(set_locals(locals mid)ef))world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcH bs pl rows n bo arr tx log buf(Yop world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).
Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yab _ _ _ D)as Bs0.
pose proof(YI _ _ _ _ Fresh Ms)as Mm.
destruct(Yecl mid ls rt(proj1 Mm)Ent)as(target&Key&KeyEx).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Ydi sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcRU start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcRX start sys g M Bs0 At Member)as(ptr&G&TLo&_);rewrite Actual in G;injection G as<-.
destruct(Y9W input ctxt s0 k sys target D At KeyS)as(owner0&B&THi);rewrite Bs in B;injection B as<-.
assert(SiteEx:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change Y6x with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YlY);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(Yic4 input ctxt s0 k sys mid lower bs bo arr pl rows n cell D U P At Cut Cat Cache Fresh)as(tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Ready&Place&Gap&Layout).
pose proof(Yibs input ctxt s0 k sys(set_locals ls(dec_clock mid))ef lower bs pl rows n bo arr tx log buf world item target ev D At SiteEx U P Time Bs Lo EndTx Work Ready Place(fun b len I=>proj1(Gap b len I))Layout KeyEx ltac:(unfold sourceBase in TLo;lia)ltac:(lia)Call)as(L&C&Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End QcYY.
Module QcYZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qhb QT Qcb QaE QH9 Qai Qaf Qc0 QJ QaW QjD Qb0 Qab QeF QcYY QhD QN Qar Qau QG Qay Qo4 Qak Qcx QcC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yic6 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\ evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\lower<=clock last/\ exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY ready tx world item/\Ych ready world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcH bs pl rows n bo arr tx log buf(Yop world item)ready.
Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq Qc0.fresh_tx_call Y6x,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(YaE Qc0.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid&Fresh&Tail).
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y6x mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YlY,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ Mid)Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(YaP _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists(set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(Yic5 input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef D At U P ltac:(lia)ltac:(lia)Cat Cache Lo Fresh(ex_intro _ vs(conj Args(conj Look Tick)))Call Mid).
Qed.
End QcYZ.
Module QcYa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Qjn Qoh Qhb Qat QZ QT Qag QQm QLC QU Qcb Qby Qaw Qav Qan Qbj Qah QaE QRa QQ QdR QJh Qac Qai QJ QjD Qb0 Qab QeG QcYW QeF QcYZ QR2 QY QN Qar Qau QG QnX Qay QQa QQ5 Qae Qbs Qcy QEw Qcx QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example constructor_keeps_cache_pointer:keeps_key(strlit "ws")Ynm YlY=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yic7 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists wrapper end_ msg fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys YhN wrapper/\ evaluate(YhN,wrapper)=(Some(panSem.Return ret),end_) /\Yl fin=Yl end_/\ lower<=clock end_/\Ya wrapper(strlit "m")msg/\ exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY wrapper tx world item/\Ych wrapper world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Yc7 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yt4 bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbQ wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yic6 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(ready&last&Ready&Ext&Exit&Time&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Place&Gap&Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd5s YHh YlY YhN ready last ret returning_system_constructor_path Ext)as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&BT&TF&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd5w start wrapper next M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcxX input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIJ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}
pose proof(Y7u ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(Ycxc ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(Y1N ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbY wrapper tx world item).
{ refine(YzS ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Cached as(_& (_&Slot) &_&Room&R).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Ych wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD ready wrapper world bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(YlB ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YU;lia.
- intros kb Small;split.
+exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(YiR wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+split.
*intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
*split.
-- intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(Yue ready tx item b len(YaQ _ _ _ R)Seg);lia.
-- exact(Yic3 wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QcYa.
Module QcYb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qck QaC Q8c QaD QZY Qjn Qhb QDf Qat QT Qag QU Qcb Qbc QfF Qaw Qav Qah QaJ QaE QQ QcW QaI QmW Qbt Qac Qai QbJ QJ QKi Qqk Qb0 Qab QZp QeG QeF QcYa QhD QY QN Qar Qau QG QnX Qay QAf QbT Qae Qbs Qcx QcC QZ Qaa Qwo Qx5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example wrapper_ws_check:keeps_key(strlit "ws")Ynm Ybe=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yic8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists en mid frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en/\ evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yht en msg te/\ Yj en msg 40=panSem.Word(n2w 30000000) /\Ygk en msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys YeH before/\ Ya before(strlit "out")out/\Yl before=Yl returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ reached Ybe entry Ycl en/\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY en tx world item/\Ych en world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Yc7 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yt4 bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbQ en world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yic7 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(wrapper&last&msg&fence&first&Site&Wrap&Exit&Time&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yibl wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(Yay _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yj wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(Ybdo start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YLI start lower M(Yab _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YJs start wrapper msg lower M(Yab _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd1g input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yht wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd65 input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YLm _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya2 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd63 entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Yc7 en bs pl rows n bo arr tx log builder msg fence first)by(exact(YDl entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:Ygk en msg bs)by(exact(Y2B entry en msg bs h stop Inputs Prefix(YQs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mw:code entry=Yi)wrapper_ws_check E)). }
pose proof G0 as(hp&_&_&Ptr&_&_&BT&Th&_).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia)Ws Cached Pl ltac:(lia))as(Cen&Pen).
assert(PaidEn:Yj en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(YQs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yo;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply YaT|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(Yibm entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop(YyK world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl) (PrefixCache kb LowKb))Prefix Ws).
Qed.
End QcYb.
Module QcYc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Q7k Qjn Qhb QDf Qat QZ QT Qag QlZ QU Qcb Qav QaE QaI Qfx QmW Qbt Qai Qaf QJ QaW Qb0 Qab QZp QeG QeF QcYb Qfp QY QN Qar Qau QG QnX Qay QbT Qek Qae Qbs Qcx QcC Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynm Ycl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yic9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists en after last frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en/\ reached Ycl en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last/\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\ Yj after msg 40=panSem.Word(n2w 30000000) /\Ydq after frame msg/\Ygk after msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys YeH before/\ Ya before(strlit "out")out/\Yl before=Yl returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ reached Ybe entry Ycl en/\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY after tx world item/\Ych after world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yt4 bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbQ after world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as Cs.
destruct(Yic8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&mid&frame&msg&te&fence&first&Visit&Body&Name&Empty&Paid&Inputs&Cont&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap&Warm&Gaps&Prefix).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yibl en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd6e input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D U P(reached_trans _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.
pose proof Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia)WsAfter Cached Pl ltac:(lia))as(Ca&Pa).
pose proof(YaP _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(YQs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yj;rewrite Keep;[exact Paid|rewrite Yo;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(Y2B en after msg bs h h Inputs Fr(YQs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(YDl en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(Yibm en after world item kb bs pl rows n bo arr tx log builder msg fence first h h(Prefix kb Low)Fr WsAfter).
Qed.
End QcYc.
Module QcYd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC Qmq Qhb QDf Qat QZ QT QlZ QU Qcb Qan QaE QEK QaI Qfx QmW Qbt Qai QJ Qb0 Qab QeG QeF QcYV QcYc Qdi Qcf Qfp QY QN Qar Qau QG Qay QbT Qek Qcx QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YicA input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists en after last frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en/\ reached Ycl en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last/\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\ Ydq after frame msg/\Ygk after msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys YeH before/\ Ya before(strlit "out")out/\Yl before=Yl returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ reached Ybe entry Ycl en/\evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YD bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya5 start world/\Yaz sys world item/\ YbY after tx world item/\Ych after world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yt4 bs tx msg item/\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\ exists finish,YCV true after finish last(ValWord frame)) \/exists u fin,reached YaA after Yce u/\ evaluate(Yce,u)=(Some(panSem.Return(ValWord frame)),fin) /\Yl last=Yl fin/\ YaV u bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\ YbY u tx world item/\Ych u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(Yic9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&after&last&frame&msg&te&fence&first&En&At&Ret&Time&Names&Layout&Packet&Link&Empty&_&Handle&Input&Caller&tx&log&buf&Bound&Log&Buf&world&item&Work&OriginCache&Cached&Pl&Gaps&Group&Records&Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
  refine(Yic2 input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)D Sys(reached_trans _ _ _ _ _ _ En At)Prior Saved _ Time Layout Link Empty Input Handle Group(conj Lo Bound)ltac:(lia) (proj1(proj1 Cat))Work Cached Pl _(Prefix _ _)Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End QcYd.
Module QcYe.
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
Import QaC Qc6V Qmq Q8L Qat QT QU Qcb Qan QbR QaG Qbo6 QaI Qb8 Qai Qee Q67 Qaf Qbo7 QJ QaW QeF QcYB QcYG Qgz QcYd Qdi Qcf Qfp Qb4 QY QN Q9t QG Qay Q1u QXw Qbmr Qab QcC Qcx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YicB input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->Yc7 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head -> (exists tailfin final rv,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ evaluate(driver,head)=(Some(panSem.Return rv),final) /\Yl tailfin=Yl final) /\ (forall packet:word 64,w2n tx<=w2n packet ->YgwK head packet) /\ (exists w q,Yaz sys w q/\YbY head tx w q) /\ forall address,YGw head tx log address ->Yn2(Yc8 head) ->YIT head ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as C.
destruct(YicA input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&other&last&frame&m&te&lower0&top&En&Child&Ret&Time& (_&M) &Layout&Packet&Link&Empty&Handle&Input&Caller&tx0&log0&buf0&Bound&J&Buf&world&item&Work&OriginCache&Cached&Pl&Gaps&Tables&Records&Cases).
assert(other=after).
{ apply(YOO sys other after C).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ En Child)(Yrf other)).
- exact(reached_trans _ _ _ _ _ _ Tail(Yrf after)). }
subst other;unfold Ya in M,Msg;rewrite Msg in M;injection M as<-.
rewrite Log in J;injection J as<-.
destruct Cases as[(Fail&_)|(u&z&Launch&Body&Back&Own&W&P)].
{ destruct(YhVJ after head(YJ _ _ C _ _ Tail)(reached_trans _ _ _ _ _ _ At Head))as(post&Prepared).
destruct(Ygyp after post(YJ _ _ C _ _ Tail)Prepared)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(Ygyn sys u launch C(reached_trans _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof Own as(_&_&_&_&_&_&_&_&_&_&_&_&_&T0&_).
rewrite Ts in T0;injection T0 as<-.
assert(Cover:YaV launch bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
{ apply(YibX launch bs tx msg fence first lower0 top _ _ Group).
exact(YBW launch bs tx msg lower0 top _(Yop world item)(fun _ _ R=>or_intror R)Own). }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(Yibd input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item D U S(reached_trans _ _ _ _ _ _ Sys Site)Tm Active Cover Quiet P W Call Base(conj Lo Bound)Records(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h&final&out&Visit&Drive&End&CHead&Storage).
pose proof(YXt sys h head C(reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(YgwL head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.
Theorem YicC input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->Yc7 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->YGw head tx log address ->Yn2(Yc8 head) ->YIT head ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(YicB input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head)))address Seed Root Fields ev rec tail Chain).
Qed.
End QcYe.
Module QcYf.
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
Import QavT Qcb QaC Qat QDf Qa9 QaI Qan Qb7 Qai Qab QN QT QJ QG QY QZ QbJ QtL Q6S Qazl Qazm Qazn Qfp Qbs QlZ Qfx QmW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YicD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process after last frame msg te tx log buf address fence first,reached body sys Ycl process/\reached Ycl process YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ opened_child_layout after frame/\Yj after frame 112=Word msg/\Yht after msg te/\ Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygk after msg bs/\Ydq after frame msg/\ YNj after tx log address/\w2n YG<=w2n bs/\Yal bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeZW input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&frame&msg&te&wrapper&returned&before&last0&packet&tx&log&buf&directory&floor&fence&first& (address&Fields) &_&Wr&_&ToProcess&Body&_&_&_&_&_&Time&_&Msg&Empty&Order&Front&_&_&_&_&Group&Active&Inputs&_).
pose proof(reached_trans _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site From))as Root.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(YeZY input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address D U1 P1 Root Msg Empty Group Fields Body Time)as(after&last&Visit&RunTail&_&_&_&Layout&_&Link&Env&_&hp&Post&Fr&_&Warm).
pose proof(YDl process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(YQs process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter(conj(Y2B process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End QcYf.
Module QcYg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ Qcc QxD Qwi Qb53 Qb5P QQ QaI Qdj Qfx QmW Qac QaA Qbn Qhk QJ Qaj QN Qap Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YicE {F}(s t:state 64 F)child msg te tx:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->evaluate(preparation,s)=(None,t) -> (forall depth dispatch ended v,reached preparation s Ya0 depth ->Yx depth=Yx s ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->YLb dispatch ended tx) ->YLb s t tx/\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Keep.
destruct(YaD YF preparation s)as(k&Work).
destruct(YCs s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;split;[exact(YesY s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(YRl false depth finish child msg te rv Code Ed Dom L E Z Body)as(en&last&v&Site&Init&Call&End).
assert(Data:Yx en=Yx s)by(unfold Yx;rewrite(f_equal(@memory _ _)Init:memory en=memory depth), (f_equal(@globals _ _)Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold Yx;now rewrite Mem,Gl)Site Init Call).
intros a A;rewrite Back,(f_equal(@memory _ _)End:memory finish=memory last),Keep.
+now rewrite(f_equal fst Data:memory en=memory s).
+unfold Qb53.journal_header,Yj;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth child _ Md Rec); [lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd7g depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcYg.
Module QcYh.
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
Import QaC QaD QT Qcc Q6S Q9V QbL QaG Qah Qb5p Qb5P Qhz QbK QQ QaI Qac Qai Qbn Qee Qaf QJ QZp Qbl Qcf Qfp QY QN Q9t QG Qak Qba Q1u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YicF input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->reached YaA after Yce s ->lower<=clock s ->YE s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->Yko s child ->reached Yce s driver head ->Yc7 after bs pl rows n bo arr tx log builder msg fence first ->YNj after tx log address ->YLb after s tx ->Yesg s log ->YGw head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(reached_trans _ _ _ _ _ _ After At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(Yesh after after s bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)address(fun _ _ H=>H)Tables(Yibl _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Fields(YesZ after tx)Keep(YbJ _ _ _ _ At)Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YYg input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YecI _ _ _ Run)as(next&Call&Tail).
assert(Step:reached Yce s YpA next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:empty_word s)by exact(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Ms);apply(Ycm s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yete s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YXt sys actual head(YJ _ _(proj1 M)_ _ Sys) (reached_trans _ _ _ _ _ _ Path Rhead)(reached_trans _ _ _ _ _ _ Path Visit))as Same.
now rewrite<-Same.
Qed.
End QcYh.
Module QcYi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaC Qc6V Qcz Qb7 QZ QT Q6S Qac4 Qaa QaG Qah Qb5P Qb55 QaJ QaN QQ Qbo6 QaI Qfx QmW Qac Qai Qhk QhF Q3X Qee Qaf Qbo7 QJ Qaj QcYg QcYh Qcf Qfp Qhx QY QN Q9t Qar QVx QG Qab Qdj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YicG input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) ->reached YaA after Yce s ->lower<=clock s ->YE s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->Yko s child ->reached Yce s driver head ->opened_child_layout after child ->Yj after child 112=Word msg ->Yht after msg te ->Yc7 after bs pl rows n bo arr tx log builder msg fence first ->YNj after tx log address -> (forall depth dispatch ended v,reached preparation after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->YLb dispatch ended tx) ->YGw head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YhVJ after head(proj1 Ma)(reached_trans _ _ _ _ _ _ At Visit))as(q&Hit).
destruct(Ygyp after q(proj1 Ma)Hit)as(post&Prep).
assert(Ready:reached YaA after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite Y4r,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u&fin&Path&Launch&_&End).
pose proof(Ygyn sys u s(YJ _ _(proj1 M)_ _ Sys) (reached_trans _ _ _ _ _ _ After Launch)(reached_trans _ _ _ _ _ _ After At))as Same;subst u.
pose proof(reached_trans _ _ _ _ _ _ Root(Yrf after))as Here.
destruct(Yd80 input ctxt s0 k lower after D U Saved Here(N.le_trans _ _ _ Time(Yay _ _ _ _ At)))as(rec&Cur&Bottom&Room).
pose proof(YMz after post(proj1 Ma)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Data).
destruct(YV0 post z rec(YJ _ _(proj1 Ma)_ _ Ready)Key Snap)as(G&Words).
injection Data as Mt Gt.
destruct(YicE after post child msg te tx Ma Layout Link Empty Prep Keep)as(K&J).
refine(YicF input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite<-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
unfold YA in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(Yes4 after bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)a(fun _ _ O=>O)Tables Header)). }
intro Eq;subst a;rewrite Yo in L by lia;lia.
- pose proof(reached_trans _ _ _ _ _ _ To After)as A.
destruct(YQi start out s after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ A At)A)as(EJ&EC).
destruct Fields as(_&_&Zero&Name&Cap&_).
unfold Yesg;rewrite EJ,EC;split;[rewrite<-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End QcYi.
Module QcYj.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaC Qc6V Qb7 QDf Qat QZ QT Qag QlZ Qcb QQT Q5G Qan QaG Qb5P QcYf Qbo6 QaI Qa9 Qfx QmW Qai Qhk Q3X Qee Qaf Qbo7 QJ QaW Qaj QcYi Qcf Qfp QY QN Q9t QG QXw Qab Qdj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example child_tail_ts:keeps_key(strlit "ts")YeWe YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YicH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->reached Yce launch driver head -> (forall msg te buf fence first,opened_child_layout after child ->Yj after child 112=Word msg ->Yht after msg te ->Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ygk after msg bs ->Ydq after child msg ->w2n YG<=w2n bs ->Yal bs tx ->forall depth dispatch ended v,reached preparation after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth YaL dispatch ->Yl dispatch=Yl depth ->evaluate(YaL,dispatch)=(Some(panSem.Return v),ended) ->YLb dispatch ended tx) ->exists address,YGw head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ M _ _ Sys)as C.
pose proof(YJ _ _ C _ _ Tail)as A.
destruct(YicD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out To U P Cut Run Prior Cell)as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&Layout&Link&Empty&Tables&Inputs&Handle&Fields&Floor&Order).
assert(other=after).
{ apply(YOO sys other after C).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ En Child)(Yrf other)).
- exact(reached_trans _ _ _ _ _ _ Tail(Yrf after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(YebV after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&_)].
{ destruct(YhVJ after head A(reached_trans _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Ygyp after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(Ygyn sys u launch C(reached_trans _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yaj _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_&_&_&J0&_).
rewrite(proj1(YQi start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as<-.
assert(Time:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(YicG input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link Empty Tables Fields(Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End QcYj.
Module QcYk.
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
Import QaC Q8L Qb7 Qat QT QU Qcb Qkh Qa5 QaG QaE Qbr QaR QaI Qb8 Qai Qee QJ Qab QeF QcY8 QhE Qpg Qgw QcYe QcYj Qcf Qfp Qb4 QY QN Q9t QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YicI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdQ start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->Yc7 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yn2 head ->Y4m head ->YIT head ->w2n log+QaE.YP<=w2n tx/\ (lower<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YGw head tx log address).
{ refine(YicH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YibV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))as Visit.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(YiMx input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D Visit U1 P1 ltac:(lia)Root Place Fields(YicC input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End QcYk.
Module QcYl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import QbmO FrameIterationWork Qa5 Qbr QaR QaI QJ Qab QcSB QcX7 QhE Qrc Qgw QN Qau.
Import Qkf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem YicJ(Live:S->Prop):YiVm start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiYP start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean&Op).
split.
- intro C;destruct(Clean C)as(Store&Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store&Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End QcYl.
Module QDo.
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
Import QcC Qoh Qbk Qde QZ QT Qag QU Qpb Qav Qan Qaa Qd6 Q5Q QKZ QaY Qey QQ Qbh Qai Qaf QJ QaW Qab QeF QpU QY Qbi QaQ Qar QHM Qau QG QnX Qc2p QaCp QbT Qae Qa7 QbA Qcy Qcx.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Lemma YicK:keeps_key(strlit "ws")Ynm YoD=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.
Lemma YicL {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop)property:YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YuI s bs property ->YuI t bs property.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YA in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(YhR s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(Yvp t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.
Theorem YicM(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoD s ->Ya s(strlit "out")packet ->evaluate(YoD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YdQ start s bs arr -> (forall hp world item,Yn s hp ->YbY s hp world item ->forall b len,YV item b len ->~YA b len(packet+n2w 40)%w) ->YdQ start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yuj hp).
{ unfold Yuj;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPS start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YlB s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yo in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(YiR s t hp top world item Cache(proj1 Span)_ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws)(YoD,s) (YJ _ _(proj1 M)_ _ Site)YicK _ t Done).
+intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YA in Cell;lia|].
apply Write;[unfold YA in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(YicL s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yo in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YicN(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached body sys YeH before/\ Ya before(strlit "out")packet/\evaluate(Yba,before)=(None,mark) /\ YdQ start mark bs arr/\ forall hp world item,Yn mark hp ->YbY mark hp world item ->forall b len,YV item b len ->~YA b len(packet+n2w 40)%w.
Theorem YicO(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YNt sys fin rv bs pl rows n bo arr cell ->YicN start sys bs arr ->YdQ start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&Ru&Out&Ev&Cache&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YDO sys u before(YJ _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoD mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yh8 _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(YdQ start(Yl fin)bs arr);rewrite RetFrame.
exact(YicM start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M Base U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Cache Apart).
Qed.
End QDo.
Module QGZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qqb QyE Qpb Qaa QwS Qb0 Qab QN Qar Qau Qlr Qcy QcC QrH Qo5 Qc9f QeG QeF QDo Qag Qbnu QnX QaCp QbT QU QT QJ QKZ QbpP Qy0 QcA Qaf QZ Qoh Qa7.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
  Definition YdB(arr:word 64):word 64:=n2w(w2n arr-48).
Lemma Y9V(arr:word 64):48<=w2n arr ->w2n(YdB arr)+176=w2n arr+128.
Proof.
intros A;unfold YdB;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.
Lemma YicP(s:state 64 HostMemory.HostMemory)ws item bs arr tx packet:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->Yaz s ws item ->Ych s ws bs ->YlZ bs arr tx packet item ->Yhy s ws bs(n2w 88) (YdB arr) (YdI(YdB arr)item)item/\ (forall b len,YdI(YdB arr)item b len ->YU b len packet 96).
Proof.
intros L A B C(h&Ptr&_&_&Base&W&Slot&Size&Older&Ready)Place Bands.
pose proof(Y9V arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg.
pose proof(YJa s h item c k(YaQ s h item Ready)Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros c k(Seg&High);specialize(Bands c k Seg);unfold YU;lia.
Qed.
Lemma YicQ {F}(s t:state 64 F)ws bs pl msg X item:Yaz s ws item ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yhy s ws bs pl msg X item ->Yhy t ws bs pl msg X item.
Proof.
intros(hp&_&_&_&_&_&_&_&_&Ready)Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(YrD s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yo by(pose proof(w2n_lt bs);lia);lia|rewrite Yo by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Yf3 s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(YJa s hp item b len(YaQ s hp item Ready)J)as Span.
destruct(Loc b len J)as[(P&E)|A].
+unfold YA in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem YicR(start sys before mark:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first packet:code sys=Yi ->YdQ start sys bs arr ->reached body sys YeH before ->Ya before(strlit "out")packet ->evaluate(Yba,before)=(None,mark) ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->Ykj before bs pl rows n bo arr tx log builder msg fence first -> (forall w q,Yaz before w q ->YlZ bs arr tx packet q) -> (forall ws item,Yaz before ws item ->Ych before ws bs ->YlZ bs arr tx packet item ->Ya5 start ws ->forall build mid,reached Yba before Ybp build ->Yl build=Yl before ->evaluate(Ybp,build)=(None,mid) ->exists next,Yhy mid ws bs(n2w 88) (YdB arr) (fun p k=>YU p k packet 96)next/\ forall en z ret,reached Yba before(Yh guestFn_merge_tx_into_block)en ->Yl en=Yl mid ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yl mark=Yl z ->clock mark=clock z ->exists w hp old others region,region(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->region c k) /\ Ycd region en z/\Yl w=Yl z/\Yh1 w hp region bs tx arr old others) ->YicN start sys bs arr.
Proof.
intros M(_&world&q&_&Work& (Name&_) &_)At Out Inc L A B C End(ws&item&_&Place&Cache&_)Layout Merge.
pose proof Cache as(_&_&_&_&_&Key&_).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as<-.
assert(Visit:reached body sys YoD mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(Y19 before mark(YJ _ _ M _ _ At)Inc)as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next&Data&Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db&_&Bb&_).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal(@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal(@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_&_&_&_&_&_&_&Gap).
pose proof(YwM mid world bs(n2w 88) (YdB arr)_(YdI(YdB arr)next)next Data(fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&Early&Late&Keep&Fw&Top).
assert(Frame:Ycd region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D&_&E&_).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(YhbI start mid mark w bs(n2w 88) (YdB arr)tx arr hp old others region world next packet Min ltac:(rewrite Y9V by lia;lia)ltac:(lia)End Work W Next Gap Early Late(eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte))Frame(eq_trans Fw(eq_sym Fz))Top).
Qed.
End QGZ.
Module QcYm.
Import Qqx.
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
Import extra.
Import HostMemory.
Import QcC Qbmr QbmO FrameIterationWork Qa5 Qbr QaR QQ QN Qau Qae.
Import QcX4 QeF Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QrH QGZ QyE.
Lemma YicS bs buf item(arr:word 64):88<=w2n bs ->w2n bs<=w2n arr ->Yiq bs buf item ->forall p k,YdI(YdB arr)item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k(Seg&High).
specialize(Gap p k Seg);pose proof(Y9V arr ltac:(lia));lia.
Qed.
  Theorem YicT(start sys head:S)lower bs arr tx packet(buf:word 64):mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->YdQ start sys bs arr -> (forall h w q,Yn sys h ->YbY sys h w q ->Yiq bs buf q) -> (exists w q,Yaz sys w q/\YbY head tx w q) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->exists ws item,Yaz x ws item) ->YiYF head lower packet ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->forall ws item,Yaz x ws item ->YlZ bs arr tx packet item/\Yiq bs buf item.
Proof.
intros M Low Ord Arr Before After(h&w&q&H&Work&Cache&Placed&Layout)Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:YdQ start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(YiaU start sys head lower bs base tx packet M Low ltac:(lia)ltac:(lia)After Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End QcYm.
Module Qpd.
Import Qjx.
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
Import Qat QT Qdw Qkh Qan Qa5 Qah Qbr QaR QQ QaI Qai QJ QcYl QcX7 Qqv Qna QiH QhE Qd7 Qpg Qrc QcTv QqO Qjp Qfp QaL QaQ QN QG Qay Qcu Qeu Qo7 QbI QaG Qab QlO QaE Qgw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YicU input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YkM head lower Live ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yrk start lower ->Y1s start lower ->YiLH head lower bs tx msg fence first Live ->YgR start(high+1) ->YwB start high ->YiMu start head lower bs tx msg fence first Live/\ YiRl head(lower+1)Live/\ YiYP start head lower bs pl rows n bo arr tx log buf msg fence first Live/\ YiVm start head lower bs pl rows n bo arr tx log buf msg fence first Live/\ YiMv start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Packets:YiMu start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:YiRl head(lower+1)Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YE in E,ActiveAt.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in ActiveAt;injection ActiveAt as<-;exact Buf. }
pose proof(YiWt input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(YiVo input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site(N.le_refl _)U P Bound Geo Front Query Journal Tables(fun x H O T=>Heads x H O ltac:(unfold lower;lia))Light LaunchReady Regions Actions)as Main.
pose proof(YicJ start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(YiYQ start head lower bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Writers)as(Rest&Move).
pose proof(YiRj input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Qpd.
Module QoM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr BBCopy QW0 QqE Qmj QbSq QqF QgG Qe4 QeD Qy7 QxV Qnj QbTE QqD Qat QZ QT QkL Qaw Qd5 Qan Qet Qcq QaF Qcn FrameIterationWork Qa5 QbU QaG Qql Qcs QaE Qbr QaR QQ QaI QbF Qb8 Qac Qji Qai QaA QJ Qab Qaj QjE QiH QhE QlL QY QN QG Qap QdY Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YicV(start head:S)lower(Inv Extra:S->Prop) (pending:S->S->N->Prop):=forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->Yq6 head(clock y) ->Extra x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->forall j,source_work YF YR(dec_clock x)=Some j ->pending(dec_clock x)y j ->YCa y base/\YFK x y credit.
Theorem YicW input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in YicV start head lower Inv Active(fun s t j=>YgEE s t j bs tx) ->YiZB start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order) &Target&J).
destruct(Yho start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
destruct(J Prefix Lx(dec_clock x)eq_refl)as(Tables&_&_&_&Warm&Core&_).
pose proof(Yhc _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(Yab _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->YCa y base/\YFK x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgED _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YkF(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YgEB input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
}
assert(Other:YgE2(dec_clock x)y j bs tx ->YCa y base/\YFK x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In&Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgE7 _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(Ygw x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yed x en ev Eq Buf)as Ben.
assert(Aen:Y7 en)by(change(Y7(Yl en));rewrite Frame;exact Arena).
pose proof(proj1(Yry x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Yvr en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32&H64&Limit&_).
exact(YgCM start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)Nest Xen Ben Aen(Ybs _ _ _)H64 Limit ltac:(change(YdH(Yl en)ev);rewrite Frame;exact Aligned)Call).
}
destruct(classical_dec(YbE(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(YgDt(dec_clock x)y j bs tx))as[Rest|Hit].
+clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(YTp op))))as[(op&Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as<-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(YjV x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YkF(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(Yry x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(YgE1 op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D M Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yed x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(YdH(Yl en)ev);rewrite Frame;exact Aligned)).
+pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as<-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(YjV x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YE x a)by(change(YE(Yl x)a);rewrite<-Frame;exact A).
destruct(Ready a Ax)as(cm&target&Lim&Ptr&Tgt&Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yj;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(YgDg input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl))) (YkF(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))Sponge U P Fee Call ltac:(lia)ltac:(change(YdH(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QoM.
Module QsA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr Qy7 Qnj Qpu QqD Qat QT FrameIterationWork Qa5 QaG Qcs Qbr QaR QQ QaI Qb8 Qbd Qai QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import Qqc Qe4 QoM QiH QhE Qgw Qgz Qaw QeG QFe.
Theorem YicX input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in(forall cut,lower<=cut ->Yq6 head cut ->forall x,live_history Inv head x ->Yan Yaq x=true ->cut<clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) ->YicV start head lower Inv Active(fun s t j=>YgEI s t j bs tx) ->YicV start head lower Inv Active(fun s t j=>YgEE s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(Yab _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Ye8 x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YgDj input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P _ Fe Call).
pose proof(Cache(clock y)ltac:(lia)Past x Hist On ltac:(lia)ev rec tail Cs)as Stored.
pose proof(proj1(YgL bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(YkC input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Caller Owner Kb)as(_&ws&item&_&Workspaces&_&_&_&CacheEn&Apart).
exists ws,item;exact(conj Workspaces(conj Apart(YcT en(Yl en)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl CacheEn))).
Qed.
End QsA.
Module QcYn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import Qbf QbIA QbUu QbUw QbZf Qbs6 Qbs8 Qc6p Qbs7 QbIR Qih QZ QT QIa QCD Qd3 Qfb QbZ Qww QaF Qaa Qao Qcd QaG QbI Qah QbO4 QyM Qhq QaU QpX QbO3 Qkt Qtp QcK7 QcK8 QQ QbO Qac QdH QJ Qab Qaj QfU QY QN SiteTracker QG Qa3 QfS Qay Qbx QcK6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YicY {F}(s h t:state 64 F)ev rec kb bs lower r:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YhzS s h ev rec lower ->qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->qbb s ev rec t/\spendable t ev<=spendable h ev/\ (forall w,YL3 ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x/\spendable x ev<=spendable h ev/\ (forall w,YL3 ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(YET opcode h P YKb YgIB M _ _ _ YgIC r t(conj Live(conj(N.le_refl _) (fun _ _ _=>eq_refl)))Run _).
- intros x y Mx Eq D B(Q&Old&Protected);split;[exact(Yp9 s x y ev rec Eq Q)|].
unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L(Q&Old&Protected)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymo(fun _=>false)q=true).
{ destruct q;cbn[Yp5]in Check;try discriminate Check;cbn[Qaj.Ymo Qab.Ymo];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(Yp9 s x z ev rec(Ygj _ NoCalls q Read x z o(Yda _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(YhzN x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Yh5y h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yo in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(Yh5y h x z ev q o w(proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(YOH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Q&Old&Protected)En Body Flow.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgIB in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(Yp9 s x z ev rec Eq Q)|unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(YgSm x z ev f args body ls rt o Mx Fr(proj1(proj1(proj1(proj1 Q))))Gas En Body Flow w Away). }
exact(N.le_trans _ _ _(Yh5x x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply YmZ in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YXn opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfx0 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(YfxE opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgIE f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcS x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(Yxa guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YDn s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)(proj1 Mx) (All _ _ At)ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YDn s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YDn s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(YOH x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good||contradiction.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YicZ input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec -> (YE t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev) /\ (forall w,YL3 ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->Ye3 ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhzW input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yah r ->qbb s ev rec z/\spendable z ev<=spendable h ev/\ (forall w,YL3 ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(YhE s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(YicY s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(YkZ input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(YwT s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(Yh5u Yz s s t ev rec(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&Pay&_).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(YhVf Yz s s t ev rec w(reached_root _ _)Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&_&Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End QcYn.
Module QrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QgG Qy7 Qat QT QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qcs Qbr QaR QQ QaI Qb8 Qbd QaA Qb9 QJ Qab QY QN QgD QG Qap.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import Qqc QoM QiH QhE Qgw.
Import Qac Qk8 BBPc Qe5 Qbs5 Qd7 Q1x QcU QoW QcYn QbI.
Import ListNotations.
Definition Yica(s t:state 64 HostMemory.HostMemory)j bs tx:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\ ~Ysj s b/\ List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).
Theorem Yicb input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YbO start lower ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in YicV start head lower Inv Active(fun s t j=>Yica s t j bs tx) ->YicV start head lower Inv Active(fun s t j=>YgEI s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[YgEH List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Ye8 x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg4P _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
assert(NoPrice:~Ye5 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0e b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)YfP)by(rewrite Code;cbn[YfP List.In];do 6 right;left;reflexivity).
pose proof(YCu(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh5s start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yh4 en ev rec).
{ change(Yh4(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
change(en=a)in Exact;subst en.
assert(Memory:YxL(lower+1)a ev rec)by(exact(Cells ev rec(proj1 A)Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(YicZ input ctxt s0 k a u ev rec(lower+1)D Caller Fe Call ltac:(lia) (proj1 A)_ Fr Gap _).
- change(Yad(Yl a)ev);rewrite Frame;exact Buf.
- exact(Yhze input ctxt s0 k a ev rec(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Caller(proj1 A)Fr L Memory).
Qed.
End QrS.
Module Qsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qat QZ QkL Qgi Qet QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qcs Qbr QaR QQ QbO QaI QbF Qb8 Qbd Qai QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qnj Qbrx Qbrp QgW Q9p Qni QyX Qn2.
Import Qb9 QgD QoM QrS QiH QhE QlL Qj1 Qjp Qk0 QaQ Qji Qy7.
Definition Yicc(s t:state 64 HostMemory.HostMemory)j:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\ ~Ysj s b/\ List.In(w2n b)[240;241;242;244;245;250;255]).
Theorem Yicd input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yjv head msg owns -> (forall x,Inv x ->YZ x bs tx msg fence first owns) ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in YicV start head lower Inv Active Yicc ->YicV start head lower Inv Active(fun s t j=>Yica s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order0) &Targets&J).
destruct(Yho start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(YgDs start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(YjV x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(J Prefix Lx en Frame)as(T&Sponge&_&_& (child&r&aa&ak&Fr&Small&Gap&St&L) &Core&Links&_).
pose proof(Yhc _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(Tables x Lx) (YuU head bs msg x ev rec tail(proj1 Targets)Cs Missing)). }
destruct(Target)as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Yci en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YTI x en bs tx msg fence first target _ A).
apply(Yvk x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(YfN input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite<-Code in Fe.
exact(Yh5e input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)ltac:(unfold Yj;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl))) (conj St Ix)Sponge U P Fe Call ltac:(lia)ltac:(change(YdH(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qsz.
Module Q50.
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
Import Qjr QbZ7 QbsG Qbrr QBG QbsF QbY4 QbZi QbZ3 QbYL QbiB QbiD QdU QJN QbiG QZ QT Qgi Qan QaF Qaa QfI QaG QbI Qah QcLA QyX QaU QbF0 Qhy QQ Qa9 QbF Qac Qai Qaq QJ QaW Qab QY QN Qdm SiteTracker QG QfS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yice input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykp s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev/\Yj t ev 32=Yj h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YN7 ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh6H input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKY input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgSt input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi2s input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgRu s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(Ygng h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh6F h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yicf input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yva s ev rec ->Yad s ev -> (YE t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\ Yj t ev 32=Yj s ev 32/\Yd9 s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(Yi2w input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart).
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(Yice input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(YaM _ _ _(proj1 Live))as((Fr&Gap&_) &_).
split.
- refine(Yh5Y 255(or_intror(or_introl eq_refl))Yz s s t ev rec St(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yl s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgOn 255(or_intror(or_introl eq_refl))Yz s s t ev rec(ev+n2w 32)%w St(reached_root _ _)Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yj y ev 32=Yj(Yl s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+exact(proj2(proj1 Saved)).
Qed.
End Q50.
Module QnY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk8 BBPc Qjr Q5Y Qrp Qe5 QdU QT QaF Qcn FrameIterationWork QbU Qam QbI Qcs Qhy QQ QaI QbF Qb8 Qbd Qac Qai QaA Qb9 QJ Qab Qaj Q50 QoM Qsz QiH Q1x Qd7 QcU QY QN Qdm QgD QG Qap.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Lemma Yicg(s t:state 64 HostMemory.HostMemory)ev rec:Yl t=Yl s ->Yva s ev rec ->Yva t ev rec.
Proof.
intros Eq(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(Ygr s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as(N& (X&Res&_) &Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(YfD bs tx msg fence first s t ev Eq Loc)|].
split;[exact(Yeg s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)|].
split;[now rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)|].
split;[exact(Ys3 s t bs tx msg fence first ev Eq Log)|].
change(YVp(Yl t)ev tail);rewrite Eq;exact Apart.
Qed.
Definition Yich(s t:state 64 HostMemory.HostMemory)j:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\ ~Ysj s b/\ List.In(w2n b)[240;241;242;244;245;250]).
Theorem Yici input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in YicV start head lower Inv Active Yich ->YicV start head lower Inv Active Yicc.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg4P _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
assert(NoPrice:~Ye5 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0e b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)YfP)by(rewrite Code;cbn[YfP List.In];do 19 right;left;reflexivity).
pose proof(YCu(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh6K start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Fields:Yva en ev rec).
{ apply(Yicg a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(Yicf input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia)Fields _).
change(Yad(Yl en)ev);rewrite Frame;exact Buf.
Qed.
End QnY.
Module QcYo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qbsy Qy7 QbtG QbtH Qbsz Qbsv QwV QOi QZ QT Qet Qaa Qao Qcd QaU QsP Qqf QaN QAF QQ QjG Qa5u QfH Q1y Qaf Qaq QJ Qaj QlC QN Qa3 QfS QKq Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yicj(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->YN site f args ->reached(Ydz(Yh f0))h site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:Yicj h f0 ev rec.
Local Definition running(limit:N)(y:S):=YmI s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YIP s y z ev rec E V)|].
unfold spendable,Ybk,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.
Local Lemma price_step limit f:middle_calls f=true ->forall site y args b ls rt z val,YN site f args ->reached(Ydz(Yh f0))h site y ->running limit y ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(YkR _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywg _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(Yfec _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh7k ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIA _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybk,Yj;rewrite !High by lia;exact Y].
split;[|exact(YsB y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Yick target x u p:reached(Ydz(Yh f0))h p x ->caller_path Yud target u p x ->prefix_gas Yud middle_calls p=true ->YmI s ev rec x ->YmI s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.
Lemma Yicl err x u p:reached(Ydz(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeV)Yh8N p=true ->YmI s ev rec x ->YmI s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)by(intros y z E _ _;exact(moved _ y z E)).
refine(Yh8R I _ _ _ Yh8N _ _(proj1 M) (evm_free YeV) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold Yh8N in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbf.arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YJ _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbND(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(YjZ(b,set_locals ls(dec_clock y))Cy(Ysq y f args b ls rt Cy Enter(Yh8P f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End QcYo.
Module QcYp.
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
Import Qb1 QT QbZ QaF Qao Qcd QfE QbI Qah QcMB Qqe QQ QjG Qac Qai QJ Qab QcYo QcRj QY QaL QN QG QBB QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yicm input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl a ->Yicj h(Yax op)ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YgC op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:Ydx Yic f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(YiKt input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End QcYp.
Module QcYq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtF Qbsw Qbsx Qbsy Qbsu Qbsn Qbru QbtG Qbt2 Qbsv Qbt3 QjN QawV QBu QT QbZ Qet Qao Qbp QaG QfE QbI QsP QaN QQ Qa5u QfH Qfd Qac QJ Qab Qaj QcYo QlC QN QfS Qa53 QKq QTF QRO Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yicn(s:S)h op ev rec x:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydz body in(op=244 \/op=250) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yicj h f0 ev rec ->YdH s ev ->caller_path Yud(request_site(YPG body))x body h ->YmI s ev rec x/\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>YgO p||Yud p) []body=Some(request_site(YPG body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh80 _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Yud p||YaoA p) []pre=Some(Y4H(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas YaoA Yh7l pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh7H(Yh7h ev) (Yh7i ev) (Yh7j ev)_ _ _(fun f=>Yh7m(before_mark YaoA pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yl h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y52(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y52 p||YaoA p) []pre=Some(Y4H(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Yud p||Y52 p) []pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yud(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YV3 _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(Y0N _ _ _ _ _ _ Early Entry);subst w.
pose proof(Yh81 u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas Yud middle_calls(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh7y _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YmI s ev rec v).
{ apply(YIP s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Yh7s h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YIP s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(Yick s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(End&J).
split;[exact End|lia].
Qed.
Lemma Yico(s:S)h op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydz body in(op=244 \/op=250) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yicj h f0 ev rec ->YdH s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YrT s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:YmI s ev rec h).
{ apply(YIP s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YmI s ev rec z ->spendable z ev<=spendable h ev ->YrT s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y52[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YEy _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjs Ynx(effect_function Yh7o 5)(Yh7n f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh7r _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh8M h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(Ykm _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh7y _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YmI s ev rec v).
{ apply(YIP s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Yh7s h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(Yicl s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(Yh8O f0 Kind)V)as(Keep&J).
change(YrT s(Yl t)ev rec);rewrite Exit;apply(Final last).
+exact Keep.
+transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(Yh8M h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End QcYq.
Module QcYr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsy QbtO Qbth Qbru Qbrt QQ7 QbtA QbtE QbtN QT QbZ Qet Qao QfE QbI Qah QaN QQ Qac Qai Qgq QJ Qab QcYo QcYq QY QN QG QfS QKq Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yicp input ctxt s0 k sys lower(s h:S)op t ret ev rec:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(body,h)=(ret,t) ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yicj h f0 ev rec ->YdH s ev ->match ret with|Some(panSem.Return _) =>Yml s t ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->YrT s t ev rec|_=>True end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Price:forall x,caller_path Yud(request_site(YPG body))x body h ->YmI s ev rec x/\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(Yicn s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View&Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(Yh8D start s h t op ev rec value Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(Ywj input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yw5 _ _ _ _ At)))as Ga.
destruct(Yh8a s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&rv&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(Yml s(Yl mid)ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(Yh8d input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(Yw5 _ _ _ _ R)))as Gu.
exact(Yh9F input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
- intros ->.
refine(Yh8K start s h t op ev rec err Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _ _).
+intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys R) (N.le_trans _ _ _ Time(Yw5 _ _ _ _ R))).
+exact(Yico s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End QcYr.
Module QrQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qat Qgi QbZ Qet QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qcs Qbr QaR QQ QbO QaI QbF Qb8 Qbd Qac Qai QJ Qab QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Import QT QbI.
Import Qbrp Qn2.
Import Qb9 QgD QoM QiH QhE Qji Qy7.
Import QnY QcYp QcYr Qbrv QsC QlX.
Definition Yicq(s t:state 64 HostMemory.HostMemory)j:=YbE s t j \/ (~YbE s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\ ~Ysj s b/\ List.In(w2n b)[240;241;242;245]).
Theorem Yicr input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in YicV start head lower Inv Active Yicq ->YicV start head lower Inv Active Yich.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(Ye8 x On)as(w&G&Pos&Tick).
refine(Yh5c start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads))Prefix Lx en Frame)as(T&_&_&_& (child&cur&aa&ak&Fr&Small&Gap&St&L) &Core&_).
pose proof(Yhc _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:YaB en ev rec)by(change(YaB(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yy9 en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(YjQ input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Caller Ix)as Layout.
assert(Buf:Yad en ev)by(change(Yad(Yl en)ev);now rewrite Frame).
assert(Ga:Y7 en)by(change(Y7(Yl en));now rewrite Frame).
pose proof(Yicm input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Disp.
exact(Yicp input ctxt s0 k sys lower en h(w2n b)z r ev rec D Sys(reached_trans _ _ _ _ _ _ Disp Hit)U P TimeSys Kind H Body Buf Ga(path_mapped _ _ _ _ M Caller)Fr Gap Ex Writers ltac:(change(YdH(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End QrQ.
Module QcYs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qbsy Qy7 Qbsv Qbs7 QbuB QbuC Qbtn Qbto QwV Qzr QOi QZ QT Qet Qaa Qao Qcd Qbp Qhq QaU QV6 QsP QbO3 Qqf QaN QAF QQ QjG QfH Qac Q1y Q5f Qaf Qaq QJ Qaj QN Qa3 QfS Qa9M QKq Qak Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yics(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb4(Yh f0))h site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:Yics h f0 ev rec.
Local Definition running(limit:N)(y:S):=YmI s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YIP s y z ev rec E V)|].
unfold spendable,Ybk,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.
Local Lemma price_step limit f:Yh9S f=true ->forall site y args b ls rt z val,YN site f args ->reached(before_mark Yb4(Yh f0))h site y ->running limit y ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(YkR _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywg _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(Yfec _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh7k ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIA _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+exact(Yfwz _ h s ev rec site args M Fr Gap Here y b ls rt _ z At(conj Bank(conj Bf Ga))Enter Body Good).
+refine(YsB y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 My)QV6.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yj;apply(YHw(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- exact(N.le_trans _ _ _(Yh5w y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybk,Yj;rewrite !High by lia;exact Y].
split;[|exact(YsB y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Yict target x u p:reached(before_mark Yb4(Yh f0))h p x ->caller_path Yud target u p x ->value_prefix Yud Yh9S p=true ->YmI s ev rec x ->YmI s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.
Lemma Yicu err x u p:reached(before_mark Yb4(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free YeV)YhAT p=true ->YmI s ev rec x ->YmI s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)by(intros y z E _ _;exact(moved _ y z E)).
refine(YhAX I _ _ _ YhAT _ _(proj1 M) (evm_free YeV) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold YhAT in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbf.arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YJ _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbND(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
*pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QV6.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbOA(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
*exfalso;exact(YjZ(b,set_locals ls(dec_clock y))Cy(Ysq y f args b ls rt Cy Enter(YhAV f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End QcYs.
Module QcYt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtF Qbsx Qbsy Qbru Q7r QQx Qbt2 QbYf QTq QbuD QbuB Qbto Qbtu Qat Qzr QjN QBu QT QbZ Qet Qao Qbp QaG QfE QbI QsP QaN QQ QfH Qfd QJ Qab Qaj QN QfS Qa53 QTF Qas QcYs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yicv(s h:S)op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=before_mark Yb4 body in(op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec ->YdH s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->YrT s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:YmI s ev rec h).
{ apply(YIP s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YmI s ev rec z ->spendable z ev<=spendable h ev ->YrT s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y52[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YEy _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjs Ynx(effect_function Yh7o 5)(Yh9m f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh7r _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh8L h t _ ev _(Yh9n f0 Kind)Mh Fr E Early eq_refl).
- destruct(Ykm _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh7y _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:YmI s ev rec v).
{ apply(YIP s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
assert(Check:Yjs Ynx(effect_function Yh7o 5)(Yh9m f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh7r _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(Yicu s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(YhAU f0 Kind)V)as(Keep&J).
change(YrT s(Yl t)ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(Yh8L h y _ ev _(Yh9n f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End QcYt.
Module QcYu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsx Qbsy QbeA Qbsu Qbf5 Qbsr Qbts Qbtv Qbtn Qbto Qbtt Qbtp Qbtu Qbtr Qcz Qzr Qqu QZ QT QbZ Qet Qao Qa51 Qbp QaG QfE QbI QaN QQ Qac QJ Qab Qaj QcYs Qa55 QY QN Qa3 QfS Qa53 QKq QRO Qas.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yicw(s:S) (site h:S)op ev rec target:let body:=Yh(Yax op)in(op=241 \/op=242) ->YH ev ->caller_path Yb4 target site body h ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped s ->w2n rec+104<=w2n ev ->YaB s ev rec ->YdH s ev ->Yics h(Yax op)ev rec ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yjp a b c d) /\ eval site YIn=Some(ValWord gas) /\ caller_path Yb4 target site(YNW body)rest/\ reached body h(YNW body)rest/\YE rest ev/\ spendable rest ev+w2n gas+100+Yao4(Yjp a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
assert(E:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark Yb4 body).
set(region:=Y1Q(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>Yb4 p||YaoA p) []body=Some region)by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ Path Cut eq_refl)as(entry&Early&Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(Yh9w _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark Yb4 region=Y1Q(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a&b&c&d&Val).
assert(Ready:YE entry ev/\spendable entry ev<=spendable h ev/\ ((op=?242)=false ->Yh9d entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(Yh9v h entry ev _ a b c d Mh Fr E Val Access)as(A&L&T);auto.
- destruct(Yh9t _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A&L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act&Initial&Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target(fun p=>Yb4 p||Yud p) []region=Some(Yh9h(YPG body)))by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ Rest Cut eq_refl)as(x&Early&After).
pose proof(Yh9j _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark Yb4 region=Y1Q(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>Yud p||Y52 p) [] (Y1Q(op=?242)(after_access pre))=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yud(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y52(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ P B Off)as(v&R&Middle).
pose proof(Yh9k _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix Yud Yh9S(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path Y52(after_access pre)v pre h).
{ refine(Yh9p _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:YmI s ev rec v).
{ destruct(YfM _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YIP s z v ev rec(eq_sym Eq)).
refine(Yh7r _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(YIP s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(Yict s h(Yax op)ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(L&Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to Yud(strlit "value")region=true)by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(Yh9i _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Keep&Same).
rewrite Value,Val in Keep.
assert(Eu:YE u ev)by(unfold YE;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(Yh9Z u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)as(gas&rest&Field&More&Rr&Er&Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ ToEntry(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(Yl h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qa3.Ybk,Yj;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End QcYu.
Module QcYv.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbf Qbsy Qwd QbeD QNU QbeC Qcz Q5u Qzr QZ QT Qao QaH Qam QaG QfE QaN QQ Qac Qaq QJ Qa4 QY QN Qa3 QfS Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma Yicx {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):mapped next ->YH ev ->w2n rec+104<=w2n ev ->YE next ev ->YmI o ev rec next ->caller_path Yb4 target u(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq YgdB q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybb(strlit "ev")72)(Seq YgdB q))next q x/\ caller_path Yb4 target u q x/\YmI o ev rec x/\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgdB,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];split;[refine(Yh7r YgdB st last o ev rec None _ _ Fr Gap View E Logic.I); [vm_compute;reflexivity|exact Mnext]|destruct(YbS _ _ _ _ _ _(YdJ st _ ev 72 Ev) (eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_&_&Keep);unfold spendable,Ybk,Yj;rewrite !Keep by(intro Bad;apply Ydy in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity]end.
Qed.
Definition Yicy {F} op(h o:state 64 F)ev rec:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeD op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YmI o ev rec x ->YmI o ev rec z/\spendable z ev=spendable x ev.
Lemma Yicz {F} op(h next u o:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yicy op h o ev rec ->reached(Yh(Yax op))h(Y6Q op)next ->YmI o ev rec next ->caller_path Yb4 target u(Y6Q op)next ->YmI o ev rec u/\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YgdC op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(Yicx _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x&Site&Tail&Len&Pay).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgdA _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgdD _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as(Same&Debit).
destruct(YfM _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Ymf _ _ _ _ At)C)).
pose proof(YdA _(Yb2 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
split;[exact(YIP o z u ev rec(eq_trans(eq_sym Data)Back)Same)|].
rewrite<-Pay,<-Debit;unfold spendable,Ybk,Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QcYv.
Module QcYw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsx Qbsy Qbsu Qbts Qbtz Qbty Qbtn Qbto Qcz Qzr QT QbZ Qet Qao Qbp QfE QbI QaN QQ Qac Qbe7 QJ Qab Qaj QcYs Qa55 QN Qa53 QKq QRO Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yid0(s h:S)op ev rec rest:let f0:=Yax op in(op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec ->YdH s ev ->let body:=Yh f0 in reached body h(YNW body)rest ->YmI s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(Ydcl op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb4 p||YrV p) []body=Some(YNW body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhA2 _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark Yb4 body)in*.
assert(A:prefix_target(fun p=>YrV p||Y52 p) []pre=Some(after_access pre))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v&Price&More).
assert(B:prefix_target(fun p=>YrV p||Yud p) [] (after_access pre)=Some(Yh9h(YPG pre)))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YV3 _ _ _ _ _ _ _ More B eq_refl)as(x&Middle&EndPath).
assert(V:YmI s ev rec v).
{ destruct(YfM _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YIP s z v ev rec(eq_sym Eq)).
refine(Yh7r _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(YIP s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix Yud Yh9S(after_access pre)=true)by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(Yict s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(Vx&_).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfM _ _ _ _ _ EndPath)as(y&Eval&Same).
apply(YIP s y rest ev rec(eq_sym Same)).
refine(Yh7r _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End QcYw.
Module QcYx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsy Qbt6 Qwd Qbsr QbeC Qbtz Qzr Qqu Qku QZ QT QbZ Qet Qaa Qao Qa51 QfE QbI Qwb Q2O QaY QaN QQ Qac Qaq QJ Qab QcVi QcYs QcYu QcYv QcYw Qa55 QY QN QG Qa3 QfS Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yid1(s h start:S)op ev rec site target:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec -> (forall x node args,YN node(strlit "get_account")args ->Y82(YeD op)h x ev rec node(strlit "get_account")args) ->YdH s ev ->caller_path Yb4 target site body h ->YmI s ev rec site/\ exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(Yjp a b c d) /\ eval site YIn=Some(ValWord gas) /\ spendable site ev+w2n gas+100+Yao4(Yjp a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
destruct(Yicw s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
pose proof(Yid0 s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:YNW body=Seq(discard "extend_memory"[Y35])(YhA3 body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YNW body)rest)in R.
change(caller_path Yb4 target site(YNW body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y2V _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Yh86 start rest z s ev rec _ M0(reached_trans _ _ _ _ _ _ Hit Rc)Fr Gap View Call)as(_&Vz&Down).
assert(Sh:YhA3 body=Y6Q op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(Yicy op h s ev rec)as Sender.
{ destruct(Yicz op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V&Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St&Obs) &B&A) &L).
destruct(Getter x node args Here x p ls rt _ fin(cut_path_reaches _ _ _ _ _ Visit) (conj(conj St(fun _ _=>eq_refl))(conj B A))Enter Run Logic.I)as(((Sf&_) &Bf&Ga) &Keep).
split.
2:{ unfold spendable,Ybk,Yj.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(YsB x fin ev L _)).
- intros q I;rewrite<- (Obs q I);apply Keep.
destruct I as([(off&Low& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yo by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcYx.
Module QcYy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsy Qwd Qbru Qbrt Q5O Qbsr Qbu5 Qbu9 Qzr Qqu QjN QZ QT QU QbZ Qet Qao Qa51 Qbp QfE QbI QGP QDV QSL QaN QQ Qac Qaq QJ Qab Qaj QcVi QcYs QcYt QcYx QN QG Qa3 QfS Qld QTF Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yid2(s h start:S)op ev rec t r:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec -> (forall x node args,YN node(strlit "get_account")args ->Y82(YeD op)h x ev rec node(strlit "get_account")args) ->YdH s ev ->evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YV9 s t ev rec r \/exists u target a b c d gas en mid,caller_path Yb4 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(Yjp a b c d) /\ eval u YIn=Some(ValWord gas) /\ reached body h Ybm en/\Yx en=Yx u/\ YFr u en/\Ya en(strlit "gas")gas/\YmI s ev rec en/\ spendable en ev+w2n gas+100+Yao4(Yjp a b c d)<=spendable s ev/\ evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yl t=Yl mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb4[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YTB;exact(proj1 call_cut)|exists YTC;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark Yb4 body,h)=(r,t)) \/exists u last,caller_path Yb4 target u body h/\reached body h target u/\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- destruct(YEy _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex& -> &Early)|(u&last&Path&Site&Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
exact(Yicv s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yid1 s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)as(View&a&b&c&d&gas&Val&Field&Budget).
destruct(YhAR s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;destruct Flow as[(v& ->)|(ex& ->)].
+change(Yml s(Yl t)ev rec);rewrite Exit;exact Done.
+change(YrT s(Yl t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybk,Yj;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End QcYy.
Module QcYz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtO Qbth Qbtc Qwd Qbrt Qbg6 QbtN Qbu5 Qcz QT QbZ Qet Qao QfE QbI Qah QQ QbO Qac QcO5 Qai Qgq Qaq QJ Qab QcVi QcYs QcYy QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yid3 input ctxt s0 k sys lower(s h:S)op ev rec t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) -> (op=241 \/op=242) ->Yl h=Yl s ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yics h f0 ev rec -> (forall x node args,YN node(strlit "get_account")args ->Y82(YeD op)h x ev rec node(strlit "get_account")args) ->QcO5.paid_ready h f0 ->YdH s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YV9 s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yid2 s h start op ev rec t r Op H Buffer Arena M(reached_trans _ _ _ _ _ _ Sys Handler)Fr Gap Stack Writers Getter Len Run Flow)as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg& (((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y5j _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(Yh8a s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(Yh95 en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Yw5 _ _ _ _ Entry))as Bound.
pose proof(Yh8d input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(Yml s(Yl t)ev rec);rewrite Frame,Same.
exact(Yh9F input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End QcYz.
Module QcZ0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 QdU Qb1 QT Qav QbZ QaF Qao Qcd QfE QbI Qqe QQ QjG Q0Q Qai Qaq QJ Qab QZm QcYs QaL QN QG QhX Qas.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yid4 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yics e(Yax op)ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:Ydx Yic name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try(left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exact(YiUi x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End QcZ0.
Module QcZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QbSE Qg8 BBCopy Qbru Qbrt Qbfy QdU Qbu5 QcM Qku QT QbZ Qet QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaG QfE QbI Qah QaJ QSl Qcs Qbr QaR QQ QbO QaI QjO Qac QVb QcO5 Qji Qai QaA QJ QgS Qab Qd7 QZm Qt9 QcYz QcZ0 QY QN Qht QCO QG Qap QnO QfO QlX Qq3 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma Yid5 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start(lower+1) ->Yrk start(lower+1) ->YB1 start(lower+1) ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->(lower+1)<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yz a ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YdH a ev ->Yml a u ev rec.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(YiB0 _ _(YiB2 _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YZ3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YE;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLY 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YV9 a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(Yid3 input ctxt s0 k sys lower a h(w2n op)ev rec z r D Sys(reached_trans _ _ _ _ _ _ Disp Hit)U P TimeSys Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval Flow).
- exact(Yid4 input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiUi o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
refine(Yh5b(w2n op)Yz a a u ev rec Kind(reached_root _ _)Fa(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcZ1.
Module QcZ2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QxL QMg QbfE QzQ QbfD Qb3 QeB Qat QlR QZ QT QU Qan QaF QQ Qai QJ Qab QBa QY QN Qar Qdm QG QHC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Theorem Yid6 input ctxt s0 k d u(entry result:S)m ca o lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->w2n YG<=w2n bs ->FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->mapped entry ->Tables entry ->Key entry ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->Yj entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->Yq1 o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->exists z last,Yl result=Yl last/\Y9s entry z/\Y0X entry z/\ (forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\ Tables z/\Key z ca/\Ycc entry z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory entry a) /\ reached(Yh guestFn_start_child)entry YUZ z/\evaluate(YUZ,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(Ygfl entry result m o(proj1 M)Cm Kind Flow EntryRun)as(z&last&_&Cx&Init&Guard&Tail&Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in*.
assert(Path:reached Yz d YgJ x).
{ refine(reached_trans _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:Ya x(strlit "kind")(n2w 2)).
{ unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(YgJ,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[YgJ Yh guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z D U P Site Path Run Time M(Yeg entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)Jx Floor Cx Cell(Ycf entry x _ _ _ _ _ _(Ya3 entry x _ _ _ _ _ eq_refl)K0)Kx Ptr Pre)as(W&Tz&Kz&Hold&Keys&Hi).
exists z,last;refine(conj Exit(conj(Ygfm _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _(conj W(conj Guard Tail))))))))).
exact(Yfa entry x z _ _ _ _ _(Ya3 entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End QcZ2.
Module QcZ3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QbfF QxL QzQ QKf QA3 Qbru QAB QdU Qb3 QeB Qat QZ Qhg QT QU Qgi Qan Qet QaF Qaa QbL Qao Qbj QFv QaG Qah Qkt QQ Qac Qai QAI QJ Qab QcZ2 QY QnA QN Qdm QG Qa3 QfS Qba.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Lemma Yid7 input ctxt s0 k d u lower ev rec(a entry result:S)m sp fp sender ca bank gas o r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz d(nonce_tail false)a ->reached(nonce_tail false)a(Yh guestFn_start_child)entry ->evaluate(Yh guestFn_start_child,entry)=(r,result) -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->Ya entry(strlit "kind")(n2w 2) ->YiX entry YfT ->Ya entry(strlit "out_start")(n2w 0) ->Ya entry(strlit "out_size")(n2w 0) ->qbb d ev rec a ->YdH a ev ->spendable a ev+w2n gas+2<=spendable d ev ->w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ybw a bs pl rows n bo arr tx log builder msg fence first ->Ycv bs tx msg fence first a sender ->Yci a bs tx msg fence first ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "contract_address")ca ->Ya entry(strlit "child_mark")sp ->Ya entry(strlit "child_mem_mark")fp ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->globals entry=globals a|+ (strlit "scratch_ptr",ValWord m) ->Yj entry m 16=panSem.Word sender ->Yj entry m 32=panSem.Word ca ->Yj entry m 152=Yj a ev 168 ->Yj entry m 160=Yj a ev 176 -> (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->Yj entry m 40=panSem.Word gas ->Yj entry m 48=panSem.Word bank -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT d result ev rec) \/exists z final m bank rv sender sp,o=Some(panSem.Return(ValWord(n2w 1))) /\ reached Yz d Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return rv),final) /\ Yl result=Yl final/\Tables z/\Key z ca/\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\ Ya z(strlit "child_mark")sp/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\Yj z m 32=panSem.Word ca/\ Yj z m 16=panSem.Word sender/\Ycv bs tx msg fence first z sender/\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=w2n rec/\ Yj z m 40=panSem.Word gas/\Yj z m 48=panSem.Word bank/\ YE z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word z/\Yd9 d z ev rec/\YdH z ev/\ spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size((St&Prior) &Buf)Len Credit Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(YggD a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Ycc a entry bs tx msg fence first).
{ intros owns R.
refine(Yjg a entry bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Ycf a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:Yq1 r)by(destruct Outcome as[(_&Ret)|(ex& -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(Yid6 bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower D Site Dispatch U P Call Cut Floor(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)Me Te K Cm Kind To Ptr Rflow Run)as(z&final&Exit&Loc&Keys&Hi&Tz&Kz&Hold&Words&Guard&Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yj z ev i=Yj entry ev i)by(intros;apply High;rewrite Yo by lia;lia).
pose proof(proj1 St)as(Ev&Cur& (w&Empty) &_).
assert(Active:YE z ev)by(unfold YE;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:Yd9 d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i&Small& ->)|Big] &_);[rewrite Yo by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->Yj z ev i=Yj a ev i).
{ intros i I;rewrite Fields by lia;unfold Yj;apply Outside;right;rewrite Yo by lia;lia. }
assert(Le:YdH z ev)by exact(YsB a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,Ybk;rewrite !SameCredit by auto;exact Credit).
destruct(Ygfo entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)as[(ex&Err&Same)|(rv&dep&Ret&Cell&Depth&Open&Body)].
- left;exists ex.
destruct Outcome as[(_&val&V)|(_&_&V)];[rewrite Err in V;discriminate V|].
split;[now rewrite<-V|].
change(YrT d(Yl result)ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _) (N.le_trans _ _ _(N.le_add_r _ _)Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One&_)|(ex&Err&V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap&Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0&H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfT List.map List.In];auto 8);exact Ca|].
split;[unfold Yj;rewrite High;[exact To|rewrite Yo by lia;lia]|].
split;[unfold Yj;rewrite High;[exact From|rewrite Yo by lia;lia]|].
split.
{ refine(YgU entry z bs tx msg fence first sender Hold _).
exact(YgU a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yj;rewrite High;[exact Gas|rewrite Yo by lia;lia]|].
split;[unfold Yj;rewrite High;[exact Bank|rewrite Yo by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QcZ3.
Module QcZ4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsu Qbcu QBJ QZZ Qbc6 QbuM QbuN QbuK Qbuq Qbt6 Q5O Qbcs Qbss QawV QZ Q6U Qet Qaa Qao Qbp Q2O Q4F Qqf QaN QQ Qaq QJ QcVi QY QN QG Qa3 QfS QRO.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yid8(start s h:S)ev rec:mapped start ->reached QG.entry_call start(creation_body false)h ->YH ev ->w2n rec+104<=w2n ev -> (forall o site args,YN site(strlit "get_account")args ->Y82(creation_prefix false)h o ev rec site(strlit "get_account")args) ->YhBv s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target(fun p=>YNb p||account_mark p) [] (creation_body false)=Some YhAi)by reflexivity.
destruct(YV3 _ _ _ _ _ _ _ To Cut eq_refl)as(y&ToY&Bind).
assert(First:prefix_target(fun p=>account_mark p||YhAn p) [] (creation_body false)=Some(YhAw false))by reflexivity.
destruct(YV3 _ _ _ _ _ _ _ ToY First eq_refl)as(z&ToZ&Rest).
pose proof(Y0N _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y2V _ _ _ _ _ _ Rest eq_refl)as(mid&Extend&DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(Yh86 start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm&Vm&Paid).
destruct(YWr _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v&ReadMsg&Last).
pose proof(Y0N _ _ _ _ _ _ Last(at_mark account_mark YhAi(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Yh7d YNb(YWq false)x y(strlit "a")One(strlit "get_account")[YVd](YWq false)eq_refl Bind)as(p&ls&rt&val&out&Entry&Run&Final&_).
pose proof(Y0N _ _ _ _ _ _ Final(at_mark YNb(YWq false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YhAj _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St&_) &Bf&Ga) &_).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y(before_mark Yjy YhAi) [YVd] (conj eq_refl eq_refl)y p ls rt _ out(cut_path_reaches _ _ _ _ _ Pick)Ix Entry Run Logic.I)as(LiveOut&Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yj x ev i=Yj mid ev i).
{ intros i Bound;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qa3.Ybk;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St&Obs) &Bf&Ga) &Len).
refine(conj(conj(conj _ _)_)(YsB mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite<-(Obs q W);apply High;destruct W as[[(i&I& ->)|Hi]_];[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End QcZ4.
Module QcZ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbcu Qbcs QoF Qav Qan QaF Qcg QbH Qc4 Qfa Qfm Qaq QJ QaS QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example address_floor_checked:check_marks[]Yz=true/\Yg2 Yz=true/\ excludes_site YmN YmT Yz=true/\ List.forallb(YaG YNb writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yid9 {F}(d x:state 64 F)second:code d=Yi ->YaK(w2n YG)(globals d) ->reached Yz d(YWq second)x ->forall hp,Yn x hp ->w2n YG<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached Yz d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Mark:YNb(YWq second)=true)by(destruct second;reflexivity).
destruct(YnV Yz d _ Code NoReset YNb Table Marks Pure Alloc _ _ Site Mark)as(h&H&Bound&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact Bound.
Qed.
End QcZ5.
Module QcZ6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbsy Qbsu Qbcu QBJ QZZ Qbup QbuM QbuN Qbuq Qbcs QRU QawV Qag Qgi QbZ Qan Qet QaF Qao Qcm Q4F QaN QQ Qac QJ Qab QcZ5 QaS QY QlJ QN QG QfS QRO.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Theorem YidA(start s d h u next pre:S)second ev rec:mapped start ->reached QG.entry_call start(creation_body second)h ->Scratch h ->code d=Yi ->YaK(w2n YG)(globals d) ->reached Yz d(creation_body second)h ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->caller_path Yjy(YDi second)u(creation_body second)h ->caller_path YhAn(YhAw second)next(creation_body second)h ->YmI s ev rec next ->evaluate(creation_prefix second,h)=(None,pre) ->YhBv s h second ev rec ->Yd9 s pre ev rec/\YdH pre ev/\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>Yjy p||YNb p) [] (creation_body second)=Some(YWq second))by(destruct second;reflexivity).
destruct(YV3 _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x&To&Rest).
assert(Cut2:prefix_target(fun p=>YNb p||YhAn p) [] (creation_body second)=Some(YhAw second))by(destruct second;reflexivity).
destruct(YV3 _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y&To2&More).
pose proof(Y0N _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YUR(creation_body second)=true/\ keeps_key(strlit "keccak_pad")YUR(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yaj _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yaj _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold Yb5;rewrite A,B;exact ScratchH. }
pose proof(Yid9 d x second Code Alloc(reached_trans _ _ _ _ _ _ Inside Site))as Low.
destruct(YhBu s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)as((((_&Obs) &_) &Al) &Cost).
destruct(YAr _ _ _ _ _ Path)as(z&Normal&End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
change(Yd9 s(Yl pre)ev rec/\YdH(Yl pre)ev/\ spendable(Yl pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End QcZ6.
Module QcZ7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbsy QBJ QZZ QbuN Qbuk QzQ Qbuq Qbu5 QRU QT QbFC QcLz QkL QcM8 Qaw Qgi QbZ Qan Qet QaF Qao QaG Qah QbEz Qcm Q4F QaN QQ Qac Qai QJ Qab QcZ4 QcZ6 QcVi QaS QY QN QG QfS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidB(s h t:S)second ev rec r:=forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid t r ->Yd9 s pre ev rec ->YdH pre ev ->spendable pre ev+2<=spendable s ev ->YV9 s t ev rec r.
Theorem YidC input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaK(w2n YG)(globals d) ->YaB s ev rec ->Yq1 r ->YH ev ->w2n rec+104<=w2n ev ->YmI s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->YidB s h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->YV9 s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRe h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target Yjy[] (creation_body second)=Some(YDi second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YAr _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-E;exact M).
exact(YhBg s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(YAr _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YE h ev)by(change(YE(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhBh s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhBv s h second ev rec).
{ destruct second;[exact(YhBw start s h ev rec M0 AtH Fr Gap)|].
refine(Yid8 start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiUf input ctxt s0 k lower d result h o ev rec Yjy(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi5W start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(YidA start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End QcZ7.
Module QcZ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QbSE QiK Qg8 BBCopy QBJ QgW QzQ Qbru Qbrt QdU Qbu5 QcM QT QU QkL Q4Z QbZ Qla Qan Qet QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QfE QbI Qah QaJ Qcs QyX QbF0 Qtj Qqf Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qab Qaj QcZ7 QcOk QcOK QaS QN QCO QG Qap Qri QcN2 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidD(a:S)op ev rec:=forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->evaluate(YfF d,e)=(r,t) ->Yq1 r ->forall bs tx msg fence first, (forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) ->YidB a e t d ev rec r.
Lemma YidE input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start(lower+1) ->YAV start(lower+1) ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->(lower+1)<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->YdH a ev ->YidD a(w2n op)ev rec ->Yml a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaK(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yl e=Yl a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->Yq1 r ->YV9 a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfF d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(YidC input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(Yh5b(w2n op)Yz a a u ev rec Kind(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcZ8.
Module QcZ9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QbcA QdU Qb3 QZ QT QU QkL Q4Z QcMb Qea Qgi QtQ QbZ QaF Qaa Qtj QbO QyU QVb QT5 Q0p Qai QJ QY QN QkG QG Qa3 QfS Qa6 Qtp Qkt QbI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Theorem YidF input ctxt s0 k lower(a u h x:S)ev rec bs tx msg fence first ls z val addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YKN a h ev bs tx msg fence first ->YaB h ev rec ->w2n rec+104<=w2n ev ->Yad h ev ->YJE h x ev ->let g:=set_locals ls(dec_clock x)in reached YbT h(Yh guestFn_get_account)g ->Ya g(strlit "addr")addr ->Ycv bs tx msg fence first h addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in qbb h ev rec post/\Yd9 h post ev rec/\Yj post ev 32=Yj h ev 32/\ spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&Journal)Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(YfE x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:Ycv bs tx msg fence first g addr).
{ refine(Ymg bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(Ya3 x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:YHl true g tx addr).
{ destruct(Yw7 bs tx msg fence first g addr Kg(proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl g bs tx addr(proj2(proj2 Ig))(Yi5L g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }
destruct(Yfo h ev rec Stack)as(cur&Cur&Lower&Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(YJZ input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first Decl(reached_trans _ _ _ _ _ _ Site Hit) (proj1 Ig)addr Phase Addr Sg ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(YfxC h x h ev rec Fr Gap(proj1 Clear)_(conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j&J&Eq)]].
- cbn in I;rewrite Yo in Lo by lia;lia.
- cbn in I;rewrite Yo in Hi by lia;lia.
- apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I,J;lia. }
exact(Yp9 h z post ev rec eq_refl(Yi3U input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first Decl(reached_trans _ _ _ _ _ _ Site Hit)U P Body ltac:(lia)Fr Gap(proj1 Ig)addr Phase Addr Sg Lower Upper(Yp9 h x g ev rec eq_refl Bx))). }
split.
- intros q(See&_);apply Watch.
+destruct See as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia.
+intros i I;apply YUD;[exact(Ydyg ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj h ev i).
{ intros i I;apply Watch;[rewrite Yo by lia;lia|].
intros j J Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybk;rewrite !W by auto;reflexivity].
Qed.
End QcZ9.
Module QcZA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QY8 Qbc7 QbcA Qbc6 QgW QbuW QzQ Qbug Qbru Qbrt QbgH QdU Qbu5 QZ QT QkL Q4Z Qgi QbZ Qet QaF Qah QaN QQ Qac Qai QJ Qab QcZ8 QcZ9 QY QN QG QfS Qbuf QbcB QbI Qkt Qtp QcNF Q74.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidG(a:S)ev rec:=forall w last o,reached Yz a Yhq w ->mapped w ->Yi4e w ev ->Yi9Y a w ev ->qbb a ev rec w ->YdH w ev ->spendable w ev+2<=spendable a ev ->Yq1 o ->evaluate(Yhq,w)=(o,last) ->YRd w last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidH input ctxt s0 k lower(a result:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,result) ->lower<=clock result ->w2n rec+104<=w2n ev ->YidG a ev rec ->YidD a op ev rec.
Proof.
intros D start U P Site DRun Low Gap Callback second h t r Kind Via E Run0 Fl bs tx msg fence first Prefix Sender pre u ls rt mid en Exec Eq Origin Entry At Out Prior Len Budget.
destruct(Sender en At)as(Named&ca&LocalKey&KeyCa&Link).
pose proof Named as(pl&rows&n&bo&arr&log&builder&sp&Fr&A&Empty&Idx&Target&_).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
pose proof(proj1(proj1(proj1(Prefix pre Exec))))as Stack.
pose proof(proj1 Stack)as(Ev&Cur&Emp&_).
assert(StackEn:YaB en ev rec)by(change(YaB(Yl en)ev rec);rewrite<-Eq;exact Stack).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Via At)as Rd.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R:r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e& -> &Err&_)|(v&w&Ok&_)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(YrT a(Yl t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- destruct(YgiI en mid ev msg bs tx fence first o Me Fr A Empty Target ltac:(lia)Flow Run)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&Arg& (Key&_) &Read&Post&Tail&Exit).
assert(Buf:Yad en ev).
{ change(Yad(Yl en)ev);rewrite<-Eq;exact(proj1(proj2(proj1(Prefix pre Exec)))). }
destruct(YidF input ctxt s0 k lower a result en x ev rec bs tx msg fence first ls' z val addr D U P Site Rd DRun Low Named StackEn Gap Buf Clear Visit Arg Key Read)as(Banks&Obs&Size&Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in*.
assert(Seen:Yd9 a post ev rec).
{ intros q I;rewrite(Obs q I),<-(f_equal memory Eq:memory pre=memory en);exact(Prior q I). }
assert(AlignPost:YdH post ev).
{ refine(YsB pre post ev Len(eq_trans Size _));unfold Yj;now rewrite(f_equal memory Eq:memory pre=memory en). }
assert(Credit:spendable post ev+2<=spendable a ev).
{ rewrite Debit;change(spendable(Yl en)ev+2<=spendable a ev);rewrite<-Eq;exact Budget. }
assert(Result:YRd post last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec)).
{ destruct(YhBS post last ev rec o(path_mapped _ _ _ _ Me Post)Fr Gap(proj1(proj1 Banks))Flow Tail)as[Reject|Warm];[now left|].
destruct Warm as(w&fin&VisitW&Fw&_&RunW&Fend).
pose proof(reached_trans _ _ _ _ _ _ Post VisitW)as PathW.
destruct(Yi9d input ctxt s0 k lower a result en w ev bs tx msg fence first D U P Site Rd DRun Low Me Named PathW)as(Row&Index).
assert(Q:qbb a ev rec post)by exact(conj(conj(proj1(proj1 Banks))Seen)(proj2 Banks)).
assert(Lw:YdH w ev)by(change(YdH(Yl w)ev);rewrite Fw;exact AlignPost).
assert(Cw:spendable w ev+2<=spendable a ev)by(change(spendable(Yl w)ev+2<=spendable a ev);rewrite Fw;exact Credit).
pose proof(Callback w fin o(reached_trans _ _ _ _ _ _ Rd PathW) (path_mapped _ _ _ _ Me PathW)Row(Index ca LocalKey KeyCa Link) (YhE a post w ev rec Fw Q)Lw Cw Flow RunW)as Paid.
change(YRd(Yl w) (Yl fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a(Yl fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a(Yl fin)ev rec))in Paid.
rewrite Fw,<-Fend in Paid;exact Paid. }
destruct Out as[(ex& -> &Err&Back)|(v&w&Return&Started&Back)].
+rewrite Body in Err;injection Err as ->.
change(YV9 a(Yl t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0&_&Fault)|(Bad&_)]];[|exact Fault|discriminate Bad].
exact(YhBU a post last ev rec _ Flow Seen AlignPost ltac:(clear -Credit;lia)Reject).
+rewrite Body in Return;injection Return as ->.
change(YV9 a(Yl t)ev rec r);rewrite Back.
refine(YhBV a post last u mid w ev rec v r(YI _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(clear -Credit;lia)Exit Started _).
destruct Result as[Reject|[(ex&Bad&_)|(Ok&Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right. }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcZA.
Module QcZB.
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
Import finite_map alist.
Import QcLP Qbf QT QU Qao QFv Qah QbO4 Qkt Qtp QQ QbO Qbd Qac QT5 Qai QJ QY Q2Z QaL QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YidI input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,YHl true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YS9 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3g x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3T input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y7K en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|exact High].
exact(Yp9 o last _ ev rec eq_refl(YDn o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
End QcZB.
Module QcZC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QWX QVL QbuW QzQ Qbru Qbrt QZ QcNF QcNB QcLl Q74 Qet QaF Qaa QbO4 QDn Qkt Qtp QsJ QQ QfH Qbn QJ Qab QcZA QDj QN QkG Qau Qa3 QfS Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YidJ(a w t:S)ev rec:mapped w ->w2n rec+104<=w2n ev ->Yi4e w ev ->Yi9Y a w ev ->qbb a ev rec w ->evaluate(QVL.Yuy,w)=(None,t) ->Yi9K a t/\qbb a ev rec t/\Yj t ev 32=Yj w ev 32/\spendable t ev=spendable w ev.
Proof.
intros M Gap(hp&row&Cell&Ready&Hp&Lim)Index Q Warm.
split;[exact(Yi9Z a w t ev M Index Warm)|].
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&_&_&K&_).
destruct(Yi4c w t ev(Yq row)ca M K Ev(conj(Ycm w ev 168 M Fr ltac:(lia)eq_refl)Cell)Warm)as(en&fin&rv&Entry&Exit&_&Tab&Key&Value&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hpe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Hp).
pose proof(YMN en fin hp row ca(n2w 1)rv(Yzp w en hp row Entry Ready)Hpe Lim Me Tab Key Value Body)as High.
destruct(Yfo w ev rec(proj1(proj1 Q)))as(sp&_&Low&HighSp).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
split.
- pose proof(YhE a w en ev rec Entry Q)as(B&P).
exact(YhE a fin t ev rec Exit(YDn a en fin ev rec Fr Gap(YYd en fin _(proj1 Me)Body)(fun q I=>High q ltac:(lia))B P)).
- assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj w ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Exit:memory t=memory fin),<-(f_equal memory Entry:memory en=memory w).
apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|unfold spendable,Ybk;rewrite !Keep by auto;reflexivity].
Qed.
Definition YidK(a:S)ev rec:=forall t last o,reached Yz a YgXy t ->mapped t ->Yi9K a t ->qbb a ev rec t ->YdH t ev ->spendable t ev+2<=spendable a ev ->Yq1 o ->evaluate(YgXy,t)=(o,last) ->YRd t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidL(a:S)ev rec:w2n rec+104<=w2n ev ->YidK a ev rec ->YidG a ev rec.
Proof.
intros Gap Next u last o At Mu Row Index Q Len Credit Flow Run.
rewrite YgXz in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w&Warm&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold QVL.Yuy in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjZ(QVL.Yuy,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YidJ a u w ev rec Mu Gap Row Index Q Warm)as(Deploy&Banks&Size&Debit).
rewrite YgXz in At.
destruct(Next w last o(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)) (YI _ _ _ _ Warm Mu)Deploy Banks(YsB u w ev Len Size)ltac:(rewrite Debit;exact Credit)Flow Tail)as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZC.
Module QcZD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbw QbcE QVL QgW QbuW QzQ Qbru Qbrt QZ QT QcNC QcNB Qet QaF Qaa Qao Qkt Qtp Qtj QQ QbO QT5 Qai QJ Qab QcZB QcZC QY QN QkG QG Qa3 QfS.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidM(a:S)ev rec:=forall t last o,reached Yz a YUQ t ->mapped t ->Yi9K a t ->qbb a ev rec t ->YdH t ev ->spendable t ev+2<=spendable a ev ->Yq1 o ->evaluate(YUQ,t)=(o,last) ->YRd t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidN input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YidM a ev rec ->YidK a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite YgY3 in At,Run.
destruct(Ygff t last(strlit "alive")One(strlit "is_account_alive")QVL.YoW YUQ o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yi9O input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia))as Post.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "alive")val(set_locals(locals t)z))in*.
destruct(Yfo t ev rec(proj1(proj1 Q)))as(cur&Cur&_&Upper).
rewrite Sp in Cur;injection Cur as<-.
pose proof(proj1(YlT t bs tx msg fence first ca Created(proj2(proj2 Ix))))as Res.
destruct(YidI input ctxt s0 k en z a ev rec val sp lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Body ltac:(lia)Fr Gap(proj1(YfE t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))ca(readable_frame true t en tx ca eq_refl(or_intror Res))Addr Sp Lo Upper(Yp9 a t en ev rec eq_refl Q))as(Bz&High).
pose proof(Yp9 a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybk;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin o Path(YI _ _ _ _ Body M)Post Banks(YsB t post ev Len(Keep 32 ltac:(auto)))ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YRd post(Yl fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a(Yl fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZD.
Module QcZE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QVL QbuW QzQ Qbru Qbrt QZ QcNF QcNB QcLl Q74 Qet QaF Qkt QQ QJ Qab QcZA QN Qau Qa3 QfS QcZC QcNC QbcE QbO QY QT Qao QU QcZD QbuQ QHE Qac QJb Q6L Qqf QdY Qa6 Qgi.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YidO(a t w:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->gas_step t w ev ->qbb a ev rec t ->qbb a ev rec w/\Yj w ev 32=Yj t ev 32.
Proof.
intros Fr Gap(G&_&_&W) (B&P).
assert(K:forall i,i<=40 ->Yj w ev i=Yj t ev i).
{ intros i Bound;apply W;intros j J Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
refine(conj(conj(Yfwd t w a ev rec Fr Gap G _ B) (Yjm t w ev _ _ P))(K 32 ltac:(lia))).
- intros q Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto.
- now rewrite G.
- intros i I;apply K;destruct I as[->|[->| ->]];lia.
Qed.
Definition YidP(a:S)ev rec:=forall w last gas o,reached Yz a YG7 w ->mapped w ->Yi9K a w ->qbb a ev rec w ->YdH w ev ->Ya w(strlit "create_gas")gas ->spendable w ev+w2n gas+2<=spendable a ev ->Yq1 o ->evaluate(YG7,w)=(o,last) ->YRd w last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidQ(a:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YidP a ev rec ->YidM a ev rec.
Proof.
intros Fr Gap Next t last o At M Index Q Len Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
destruct(YhB6 t last ev o M Fr Act Flow Run)as[(Step&Loss)|(w&fin&gas&Visit&Step&Names&Arg&Bound&Tail&Exit)].
- destruct(YidO a t last ev rec Fr Gap Step Q)as(((Stack&Obs) &_) &Size).
left;refine(conj(conj Stack _)(conj Size Loss)).
intros q I;rewrite(Obs q I);symmetry;exact(proj2(proj1 Q)q I).
- destruct(YidO a t w ev rec Fr Gap Step Q)as(Banks&Size).
pose proof(Next w fin gas o(reached_trans _ _ _ _ _ _ At Visit)(path_mapped _ _ _ _ M Visit) (Yi9M a t w ev Index Act Step Names)Banks(YsB t w ev Len Size)Arg ltac:(lia)Flow Tail)as Paid.
change(YRd w(Yl fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a(Yl fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
+intros q I;rewrite(Obs q I:memory last q=memory w q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
+change(spendable last ev<=spendable w ev)in Loss;lia.
Qed.
End QcZE.
Module QcZF.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbca Qbcj Qbcp Qb9i Qb9o QT QU QcLi QcLh QcLf Qao Qah Qkt Qtp QQ QbO Qac QT5 Qai Qaf QJ QgS Qab Qfn QnN QY QaL QN QkG QqV QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YidR input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->qbb o ev rec s ->forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ intros addr _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YhE o s x ev rec Ex I)as Ix.
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
intros addr Hi.
rewrite(f_equal memory Et:memory t=memory b),<-(f_equal memory Ex:memory x=memory s).
transitivity(memory a addr).
- refine(YgZ9 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
- rewrite(f_equal memory Ea:memory a=memory y).
apply(Yf3D x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia.
Qed.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YidS input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycr en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoG en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4S input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoG en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yfo en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3U input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YhE o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
intros addr Hi;rewrite(f_equal memory Frame:memory z=memory last).
transitivity(memory x addr).
2:{ exact(YJZ input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YidR input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycr mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YhE o mid x ev rec eq_refl Im)addr Hi).
Qed.
End QcZF.
Module QcZG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbw QVL QgW QbuW QxL QzQ QJb Qbru Qbrt Qb3 QeB QZ QT QU QkL QcLi QcNB QLI QcNK Qet QaF Qaa Qao Qkt Qtp Qtj QQ QbO Qai QJ Qab QcZE QcZF QY QN QG Qa3 QfS.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidT(a:S)ev rec:=forall t last gas o,reached Yz a gc_t2 t ->mapped t ->(exists child,Yi94 t child) ->qbb a ev rec t ->YdH t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->Yq1 o ->evaluate(gc_t2,t)=(o,last) ->YRd t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidU input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YidT a ev rec ->YidP a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold YG7 in At,Run.
destruct(Ygff t last(strlit "deployable")One(strlit "account_deployable")QVL.YoW gc_t2 o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
pose proof(Yi9l input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia) (dispatch_journal input ctxt s0 k a _ _ _ D Site Path(proj1 journal_globals_fixed)))as Post.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "deployable")val(set_locals(locals t)z))in*.
assert(Seed:deploy_seed en).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
pose proof(YfE t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
assert(Ce:Yci en bs tx msg fence first ca)by exact(Ycf t en bs tx msg fence first ca(Ya3 t en _ _ _ _ _ eq_refl)Created).
destruct(YlT en bs tx msg fence first ca Ce(proj2(proj2 Ie)))as(Tk&Bk).
exact(conj Floor(conj(proj1 Ie)(conj Tk(conj Bk Addr)))). }
pose proof(Yp9 a t en ev rec eq_refl Q)as Qe.
pose proof(Yi4T input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as Bz.
pose proof(YidS input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as High.
assert(ArgPost:Ya post(strlit "create_gas")gas).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg. }
pose proof(Yp9 a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybk;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin gas o Path(YI _ _ _ _ Body M)Post Banks(YsB t post ev Len(Keep 32 ltac:(auto)))ArgPost ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YRd post(Yl fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a(Yl fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a(Yl fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZG.
Module QcZH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbfA QgW QbuT QbuW QxL QzQ QbuU QA3 Qbru Qbrt QAB QdU Qb3 QeB QZ QU QLI QFk QE8 QB0 QLA Qet QaF Qaa Qao QaG QbO4 Qkt Qtp QQ QbO Qac Qai QJ Qab QcZG QcZE QY QN QkG QG Qa3 QfS.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidV(a:S)ev rec:=forall t last gas o,reached Yz a(nonce_tail false)t ->mapped t ->Yi94 t ev ->qbb a ev rec t ->YdH t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->Yq1 o ->evaluate((nonce_tail false),t)=(o,last) ->YRd t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a last ev rec).
Lemma YidW input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YidV a ev rec ->YidT a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M(child&Index)Q Len Arg Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
assert(EvEq:child=ev).
{ destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&_&A&_).
unfold YE in A,Act;rewrite Act in A;now injection A. }
subst child.
destruct(YhBA t last ev o M Act Flow Run)as(hit&x&stop&To&Step&Names&Gas&Debit&Arm&Exit).
destruct(YidO a t x ev rec Fr Gap Step Q)as(Qx&Lx).
destruct(Yi95 t x ev Index Step Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&_&Ax&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M To)as Mx.
destruct(YgfS x stop hit sender o Mx Addr Flow Arm)as(en&fin&rv&after&SiteN&Init&KeyN&Nonce&Out&Loc&Path&Tail).
pose proof(reached_trans _ _ _ _ _ _ At To)as Rd.
pose proof(reached_trans _ _ _ _ _ _ Rd SiteN)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoA x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx SiteN)as Me.
assert(Read:Ycv bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Ycf x en _ _ _ _ _ _(Ya3 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
pose proof(YhE a x en ev rec Init Qx)as Qe.
destruct(Yfo en ev rec(proj1(proj1 Qe)))as(sp&Sp&Lower&Upper).
destruct(Yi3Z input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Me Te KeyN Read Je Sp Floor Nonce ltac:(lia))as(_&High).
pose proof(YhE a fin after ev rec Out(YDn a en fin ev rec Fr Gap(Yi3n en fin sp rv Me Sp Nonce) (fun q H=>High q ltac:(lia)ltac:(lia))(proj1 Qe)(proj2 Qe)))as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yj after ev i=Yj x ev i).
{ intros i I;unfold Yj;rewrite(f_equal memory Out:memory after=memory fin),<-(f_equal memory Init:memory en=memory x).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Size:Yj after ev 32=Yj t ev 32)by exact(eq_trans(Keep 32 ltac:(auto))Lx).
assert(Budget:spendable after ev=spendable t ev).
{ rewrite<-Debit;unfold spendable,Ybk;rewrite !Keep by auto;reflexivity. }
pose proof(path_mapped _ _ _ _ Mx Path)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Rd Path)as After.
enough(YRd after stop ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a stop ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a stop ev rec))as Paid.
{ change(YRd after(Yl stop)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT a(Yl stop)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml a(Yl stop)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I:memory last q=memory after q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Budget in Loss. }
destruct hit.
- left;pose proof(proj1(proj1 Banks))as St.
exact(conj(proj1(YgfY after stop ev rec o Ma Fr Gap St Flow Tail)) (YhB9 after stop ev rec o Ma Fr Gap St Flow Tail)).
- refine(Next after stop gas o After Ma _ Banks(YsB t after ev Len Size)_ ltac:(rewrite Budget;exact Credit)Flow Tail).
2:{ unfold Ya;rewrite Loc,Gas;exact Arg. }
destruct(Yi99 input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Me Te KeyN Read Je Floor Nonce ltac:(lia))as(Tf&Pres).
destruct(YoA fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Ycf en fin _ _ _ _ _ _ Pres Ke))as(Ta&Ka).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj(proj1(proj1(proj1(proj1 Banks))))(conj Ta(conj _(conj _(conj _(conj Floor(conj _ Ka)))))))).
+unfold Ya;rewrite Loc;exact Addr.
+exact(YgU en after bs tx msg fence first sender(Yfa en fin after _ _ _ _ _ Pres(Ya3 fin after _ _ _ _ _ Out))Read).
+rewrite(dispatch_journal input ctxt s0 k a _ after _ D Site After(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k a _ en _ D Site Visit(proj1 journal_globals_fixed));exact Je.
+unfold Ya;rewrite Loc;exact Ca.
Qed.
End QcZH.
Module QcZI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QbfR QbuY Qbru Qbrt QAB QdU QZ Qhg QT QU Qan Qet QaF Qkt Qac QJ Qab QcZH QY QN QkG Qdm QfS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YidX(d:S)ev rec:=forall(a site final:S)m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first,reached Yz d(nonce_tail false)a ->reached(nonce_tail false)a(Yh guestFn_start_child)site ->evaluate(Yh guestFn_start_child,site)=(r,final) -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->Ya site(strlit "kind")(n2w 2) ->YiX site YfT ->Ya site(strlit "out_start")(n2w 0) ->Ya site(strlit "out_size")(n2w 0) ->qbb d ev rec a ->YdH a ev ->spendable a ev+w2n gas+2<=spendable d ev ->w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ybw a bs pl rows n bo arr tx log builder msg fence first ->Ycv bs tx msg fence first a sender ->Yci a bs tx msg fence first ca ->Ya site(strlit "cm")m ->Ya site(strlit "contract_address")ca ->Ya site(strlit "child_mark")sp ->Ya site(strlit "child_mem_mark")fp ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->globals site=globals a|+ (strlit "scratch_ptr",ValWord m) ->Yj site m 16=panSem.Word sender ->Yj site m 32=panSem.Word ca ->Yj site m 152=Yj a ev 168 ->Yj site m 160=Yj a ev 176 -> (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) ->Yj site m 40=panSem.Word gas ->Yj site m 48=panSem.Word bank -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT d final ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml d final ev rec).
Lemma YidY(d:S)ev rec:w2n rec+104<=w2n ev ->YidX d ev rec ->YidV d ev rec.
Proof.
intros Gap Next a stop gas o Path Ma(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Sender&Key&J&Floor&Ca&New)Q Len Arg Budget Flow Run.
pose proof(proj1(proj1 Q))as Stack.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Cap).
rewrite Sp in Ptr;injection Ptr as<-.
destruct(YhBJ a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Gx&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YhBL x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Gx Flow Body)as(m&caller&mid&bank&Visit&Cm&Cs&Ms&Fs&_&Fits&Room&Gl&From&To&A&B&Outside&Gas&Bank&Tail&Exit).
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Mx Visit)as Mc.
destruct(YggB caller mid m sp fp ca o(proj1 Mc)Cm Ms Fs Cs Flow Tail)as(site&final&r&Site&Frame&Msg&Kind&MarkSite&MemMark&Start&Size&Contract&Scalar&Child&End2&Result).
assert(Back:Yl stop=Yl final)by exact(eq_trans End(eq_trans Exit End2)).
right;change((exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YrT d(Yl stop)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\Yml d(Yl stop)ev rec)).
rewrite Back.
refine(Next a site final m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first Path(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Site))Child Result Kind Scalar Start Size Q Len Budget Floor J T Key New Msg Contract MarkSite MemMark Low Fits Room Cap _ _ _ _ _ _ _ _).
all:try(rewrite(f_equal globals Frame:globals site=globals caller);exact Gl).
all:unfold Yj;rewrite(f_equal memory Frame:memory site=memory caller);assumption.
Qed.
End QcZI.
Module QcZJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY8 Qbub QxL QJO QzQ QbuV Qbfh Qbuc QJP Qbfg QA3 Qbud Qbtb QbgR Qbg8 QdU QeB Qat QZ Qgi Qet QaF Qaa QbL Qao Qbj Qah QbK QQ Qac Qai QJ QaW Qab Qaj QY QN QG Qba Qas QcZ3 QcZI Qb3 QgW QAB Qdm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YidZ input ctxt s0 k d u lower ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YidX d ev rec.
Proof.
intros D start Site U P CallD CutClock Fr Gap a e last m0 sp0 fp sender0 ca bank0 gas o r bs pl rows n bo arr tx log builder msg fence first Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0.
assert(Time:lower<=clock(snd(evaluate(Yz,d))))by(now rewrite CallD).
destruct(Yid7 bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u lower ev rec a e last m0 sp0 fp sender0 ca bank0 gas o r D Site U P CallD CutClock Fr Gap Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0)as[Fault| (z&done&m&bank&rv&sender&sp&Ret&Reach&Eval&Back&Tbl&K&Cm&Kind&Sc&Sp&Room&Cap&Off&Size&Ca&Target&From&Sender&Ptr&Low&Below&Gas&Bank&Ez&Cz&Empty&Obs&Length&Budget)].
{ now left. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(Yggg Yz d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Sep&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower.
pose proof(Yeg z op bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Tbl)as Tp.
pose proof(Ycf z op bs tx msg fence first ca(Ya3 z op _ _ _ _ _ E)K)as Kp.
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
destruct(YhBP op opened entry m ca ev rec child cr gas bank Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other ltac:(unfold Yj;rewrite Me;exact Gas)ltac:(unfold Yj;rewrite Me;exact Bank))as(Zero&Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite<-(dispatch_journal input ctxt s0 k d _ a _ D Site Route(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ refine(YgU z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya3 z op bs tx msg fence first E owns Rt)). }
assert(Start:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(Yh94 input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YhBQ d z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)Record Zero Upper(eq_trans(f_equal(@Yx _)Back)End)_ Length _ Paid).
- exact Obs.
- rewrite Total;exact Budget.
Qed.
End QcZJ.
Module Qpn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk8 BBPc QbSZ Qbrs Qbrt QbSh Qe5 QT Qet Qcn FrameIterationWork QbU QaG Qcs QQ QaI QbF Qb8 Qbd Qac Qai QaA Qb9 QJ Qab QoM QrQ QiH Q1x Qd7 QcU Qjp QcZ1 QY QVO QaQ QN QG Qap.
Import QcZJ QcZI QcZH QcZG QcZE QcZC QcZD QcZA QcZ8 Qao.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAJ.
Import SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yida(start head:S)lower(Inv Active:S->Prop):=YicV start head lower Inv Active YbE.
Theorem Yidb input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->YbO start lower -> (forall x,Inv x ->exists owns,YZ x bs tx msg fence first owns/\Yjv head msg owns) ->let Active:=YhO start head bs pl rows n bo arr tx log buf msg fence first Inv in Yida start head lower Inv Active ->YicV start head lower Inv Active Yicq.
Proof.
intros D start main M Sys Path U P TimeSys Seeds Owners Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other Done)|].
assert(Code:w2n b=241 \/w2n b=242 \/w2n b=240 \/w2n b=245)by(cbn[List.In]in In;intuition congruence).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Ye8 x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg4P _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
assert(NoPrice:~Ye5 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi0e b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
destruct Code as[->|[->|[->| ->]]];reflexivity. }
assert(Writer:List.In(w2n b)YfP)by(destruct Code as[->|[->|[->| ->]]];cbn[YfP List.In];auto 24).
pose proof(YCu(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first Inv Root Owners)as(GS&Creates&AWH&_).
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdH x ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YE in E,A;rewrite E in A;injection A as<-;exact L. }
assert(Result:Yml x y ev rec).
{ change(Yml a(Yl y)ev rec);rewrite EndClock.
destruct(classical_dec(w2n b=241 \/w2n b=242))as[Paid|Unpaid].
2:{ assert(Cr:w2n b=240 \/w2n b=245)by tauto.
assert(Low:lower<clock result)by(rewrite EndClock in Time;exact Time).
exact(YidE input ctxt s0 k lower D U P AWH Creates head x y j Root Prefix On Run Next ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Cr ev rec Live Buf Fr Gap Arena Aligned(YidH input ctxt s0 k lower a result(w2n b)ev rec D U P Site RunCall ltac:(lia)Gap(YidL a ev rec Gap(YidN input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YidQ a ev rec Fr Gap(YidU input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YidW input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YidY a ev rec Gap(YidZ input ctxt s0 k a result lower ev rec D Site U P RunCall(N.lt_le_incl _ _ Low)Fr Gap))))))))). }
exact(Yid5 input ctxt s0 k sys lower D U P AWH Light GS head x y j Root Prefix On Run Next ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Paid ev rec Live Buf Fr Gap Arena(reached_trans _ _ _ _ _ _ Path Loc)Sys TimeSys Aligned). }
destruct(YC6(dec_clock x)y j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&childmsg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgB5 x y base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgBg x y ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit x y ev rec tail root stack base credit child fresh kind childmsg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Debit).
split;[exact Align|intros _ _ _ _ _;exact Debit].
Qed.
End Qpn.
Module QpN.
Import Qjx QcP9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QcM QZ Qgi Qcn FrameIterationWork Qa5 QbR QaG Qbr QaR QaI Qai QJ QN QG Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yidc(x y:S):=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->YE y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\ Yd9 x y parent prev/\Yj y parent 32=Yj x parent 32.
Lemma Yidd input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->Yidc x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
intros c r p b tail(A&B&Ch0).
pose proof(proj1 Ex)as(Ev&Cur&_);unfold YE in Ev.
rewrite Ev in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(Ymq x _ _ _ Ch _ Ch0)as Eq;injection Eq as<- <- <-.
refine(conj R5(conj R6(conj Obs _))).
apply W;right;exists 32;split;[cbn;tauto|reflexivity].
Qed.
End QpN.
Module QsI.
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
Import QfR Qmj QpN Qbs2 Qbs3 Qao Qad Qaa QaG QbR Qcp QbY3 QeD Qt4 QXe QcM QZ QgB QdQ Qdw Qcw Qge Qcn FrameIterationWork Qa5 QaR QQ QbO Qb9 QJ Qab QcSW Qgw Qgz QY QfS Qcu.
Import QcWs QcWq Qp1 QqM Qat QaP QzM Qkx Qu5 QB8 Q9c Qbge QcWr Qa3 QcWv QcKI Qbgj Qjk QN QU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yide(start s en z t:S)child top p r tail base n:YbX start s ->YaI s child top((p,r)::tail) ->YDr s base n ->YkO s en ->mapped z ->Ycp t -> (Yl t=Yl z \/exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl t=Yl u) ->Yidc s t ->YH p ->scratchStart<=w2n r ->w2n r+104<=w2n p ->spendable z p<=spendable en p+spendable en child ->YCa t base/\YFK s t n.
Proof.
intros Bank Current Meter Protection M(v&b&_&_&_&Stack)End Words Fr Lo Gap Paid.
destruct(Words child top p r tail Current)as(A&C&Obs&Len).
pose proof Stack as(V&B&_);unfold YE in V,A;rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Tail:spendable t p<=spendable z p).
{ change(spendable(Yl t)p<=spendable(Yl z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;reflexivity|].
assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya6 u p r)by(change(Ya6(Yl u)p r);now rewrite<-U).
rewrite U,<-H;exact(proj2(Yh5p h u p r Mh L Fr Gap Run)). }
refine(Yh5n start s en t child top p r tail base n Bank Current Meter Protection A C _ _(N.le_trans _ _ _ Tail Paid)).
all:pose proof(proj1 Protection)as High;change(w2n Yy)with scratchStart in High.
- intros a H;rewrite Obs by exact H;symmetry;apply High.
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt p);lia)|];lia.
- rewrite Len;unfold Yj;symmetry;apply High;destruct Fr as(_&Hi&_).
change(w2n p+280<=2965299200)in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Cleanup.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Lemma Yidf(start pre en:S)child0 rec0 p0 prev0 tail:YbX start pre ->YaI pre child0 rec0((p0,prev0)::tail) ->YH p0 ->YkO pre en ->YlW en p0 prev0.
Proof.
intros Bank Chain Fp Hentry.
pose proof(YfDl start pre child0 rec0 p0 prev0 tail(Yfyi start pre Bank)Chain)as Bk.
destruct(proj1(YcNQ pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yj en p0 i=Yj pre p0 i).
{ intros i Small;unfold Yj;rewrite(proj1 Hentry).
- reflexivity.
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold YiV,Ybk;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side.
Qed.
Definition Yidg(x:S) (cut:N):= (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->Yaw en ->YkO x en ->Ysr x en child rec p r kind m tail ->evaluate(Qcw.finish_body,en)=(Some result,z) ->cut<=clock z -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (kind=n2w 2 ->forall sn t,reached Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")m ->evaluate(YcA,sn)=(None,t) ->cut<=clock t ->returned_deposit en en t child m ->YiXw en t child rec m bs tx msg fence first[(p,r)])).
Lemma Yidh(start x y:S)base credit j:mapped x ->YbV bs tx log bo arr floor ->Yaw x ->payment_packet start bs tx msg fence first x ->receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall p rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word p ->holds(suspended_output p rec)(memory x)) ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Yi08 x bs tx msg fence first ->YbX start x ->Ycp y ->YDr x base credit ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->Yidc x y ->Yidg x(clock y) ->YCa y base/\YFK x y credit.
Proof.
intros M Geo Links Packet Journal Outputs Storage Created Bank St Meter Run On Clean Words Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof Bank as(ev&cur&rest&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(Act&C&_).
pose proof(Storage ev cur rest(conj Act(conj C Spill)))as Head.
destruct(YiN0 mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mid Geo(Ycb x mid Eq Links) (YgL _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Eq Head)Epi)as(Ge&Prot&_).
pose proof(Yps x mid en(Ynk x mid Eq) (Yps mid ep en Prot(Ynk ep en Same)))as Protection.
destruct(Y0n start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycb ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _ A At))as SitePath.
pose proof Parent as(_&_&_&_&Lo&Between&Room&Fr&Gap&_).
assert(Low:scratchStart<=w2n r)by lia.
pose proof(Yidf start x en child rec p r tail Bank(proj1 Parent)Fr Protection)as RoomBank.
assert(Debit:forall result,evaluate(Qcw.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->spendable z p<=spendable en p+spendable en child).
{ intros result Call Flow.
pose proof(Site mid ep en z result child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(Ya7 _ _ _ _ _ _ _ _ SitePath Run Call)Flow)as Creation.
destruct(YiXa start x mid ep en child rec p r tail kind m bs pl rows n bo arr tx log buf msg fence first floor M Bank Parent Packet Journal Geo(Storage child rec _(proj1 Parent))Eq Epi Same(Outputs p rec(proj1(proj2(proj1 Parent))) (proj1(proj1(proj2 Parent)))))as(Park&Ready).
destruct(classic(kind=n2w 2))as[K|K].
{ subst kind.
exact(YiXm x en z bs pl rows n bo arr tx log buf msg fence first child rec p r m tail result(clock y)Parent Me(YiXl x en bs pl rows n bo arr tx log buf msg fence first child rec p r m tail(clock y)Parent Me RoomBank Ready(YiXy start x en bs pl rows n bo arr tx log buf msg fence first floor child rec p r m tail(clock y)Me Bank Protection Parent Gen Geo Ready Park(Yi09 start x mid ep en bs tx msg fence first(proj1 Mid)Eq Bank Created Epi Test Same Prot) (Creation eq_refl)))Flow Call(Ya7 _ _ _ _ _ _ _ _ SitePath Run Call)). }
exact(YiXe x en z bs pl rows n bo arr tx log buf msg fence first child rec p r kind m tail result Parent K RoomBank Me Ready Flow Call). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- pose proof(Debit _ Call(or_introl(ex_intro _ rv eq_refl)))as Pay.
exact(Yide start x en z y child rec p r tail base credit Bank(proj1 Parent)Meter Protection(YI _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Words Fr Low Gap Pay).
- pose proof(Debit _ Call(or_intror(ex_intro _ exn eq_refl)))as Pay.
refine(Yide start x en z y child rec p r tail base credit Bank(proj1 Parent)Meter Protection(YI _ _ _ _ Call Me)St _ Words Fr Low Gap Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QsI.
Module Qjg.
Import Qtt Qk9 Qpr Ql6 Qgz Qpp.
Import BBCopy QaJ.
Import QY Qab Qeb QsD QpI Qsc Qpz QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qg6 QcM Qat Qb1 Qdw Qan QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qb8 Qai Qb9 QJ Qaj QrV Qo2 Qna QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QjK QcF Qb4 QaQ QN QgC QG Qa3 Qay Qcu.
Import Qrc Qqv Qo7 QcU Qgw QjE Qr5 Qpe Qad Qah Qh0 QeD Qe4 Qbr Qac QT QaL Qpd QoM QsA QrS Qsz QnY QrQ Qpn QaE QpN QsI Qcs QjP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YP9 {F}(s:state 64 F)dir lo hi(small large:word 64->N->Prop): (forall p len,small p len ->large p len) ->Yfv dir lo hi small s ->Yfv dir lo hi large s.
Proof.
intros Incl(h&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds).
Qed.
Definition Yidi(start head:state 64 HostMemory.HostMemory)lower(Live:state 64 HostMemory.HostMemory->Prop)bs pl rows n bo arr tx log buf msg fence first:=forall cut x,lower<cut ->cut<clock x ->Yq6 head cut ->Qbr.driver_prefix head x ->Yan Yaq x=true ->live_history Live head x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Yidg bs tx msg fence first x cut.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Local Abbreviation S:= (state 64 HostMemory.HostMemory).
  Definition Yidj(x:S):=Yfv dir(w2n arr+128) (w2n tx)owns x/\ exists sel,Yfv dir(w2n arr+128) (w2n tx)sel x/\Yf2 sel x/\ forall b len,sel b len ->owns b len.
Definition Yidk(start head a:S)(op:word 8)lower:=exists pre,Qbr.driver_prefix head pre/\Yan Yaq pre=true/\ lower+1<=clock pre/\Yl a=Yl pre/\live_history L head pre/\ YhO start head bs pl rows n bo arr tx log buf msg fence first L pre/\ Yip bs pl rows n bo arr tx log buf msg fence first pre/\ ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a) /\ Yidj pre.
  Definition Yidl(s:S)lower cut:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a cut ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Definition YLg(start s:S)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yidk start s a op lower ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Definition Yidm(start s:S)cut:=forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x/\ Yip bs pl rows n bo arr tx log buf msg fence first x/\ Yidj x.
Theorem Yidn(start s:S)lower:code start=Yi ->reached QG.entry_call start driver s ->YLg start s lower -> (forall cut,lower<=cut ->YkM s cut L ->Yidl s lower(cut+1) ->Yidm start s cut) ->forall cut,lower<=cut ->YkM s cut L ->Yidl s lower cut.
Proof.
intros Code At Writers Build.
enough(All:forall budget:nat,forall cut,lower<=cut ->clock s<=cut+N.of_nat budget ->YkM s cut L ->Yidl s lower cut).
{ intros cut Le;exact(All(N.to_nat(clock s))cut Le ltac:(lia)). }
induction budget as[|budget IH];intros cut Le Size Fuel.
- intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist).
pose proof(Yay _ _ _ _(Yck s pre Past));lia.
- assert(Previous:Yidl s lower(cut+1)).
{ apply IH;[lia|lia|].
intros x Past On Tick;exact(Fuel x Past On ltac:(lia)). }
pose proof(Build cut Le Fuel Previous)as Heads.
intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist)Live.
refine(Writers a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time _ Live).
destruct(Heads pre Hist On Tick)as(Active&Storage&Limit).
exists pre;refine(conj Past(conj On(conj _(conj Same(conj Hist(conj Active(conj Storage(conj _ Limit))))))));[lia|].
intro Need;exact(proj1(YHi start a pre Code(reached_trans _ _ _ _ _ _ At Hit)Same(Fuel pre Past On Tick Hist a op Same Hit Fetch(or_intror Need)))).
Qed.
Lemma Yido input ctxt s0 k sys(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 s)) ->Yli(Yc8 s) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->Yidi start s lower L bs pl rows n bo arr tx log buf msg fence first -> (forall cut,lower<=cut ->YkM s cut L -> (forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdR L s a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf2 sel s -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdR L s a cut ->Yf2 sel a) ->forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yidj x) ->YLg start s lower ->YkM s lower L/\Yidl s lower lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Seed Sys Path TimeSys Log Pending Limits Supply.
assert(Map:mapped start)by exact(conj Code(YQ guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,YZ x bs tx msg fence first owns ->YgB0 x).
{ intros x(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(After:w2n log+YP<=w2n tx)by(destruct Geo as(_&JEnd&Gap&Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Build:forall cut,lower<=cut ->YkM s cut L ->Yidl s lower(cut+1) ->Yidm start s cut).
{ intros cut Le Fuel Dispatch.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->YdR L s a(cut+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre&Prefix&Guard&Tick&Same&Hist)Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia) (ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(YiZA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(YiZ8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions&Heads).
destruct(Seeds cut Le)as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Uc1:YC QG.entry_call start(cut+1))by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YB QG.entry_call start(cut+1))by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->YZ y bs tx msg fence first owns/\ Yam y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(Yet y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(YicU input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&Motion&Steps).
assert(Every:forall x,live_history L s x ->Yan Yaq x=true ->cut+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(YYE input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,YdR L s a cut ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&T&Same&Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Same(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y7C s(clock last-1)).
{ refine(YiYT input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full&Stack&Own0&Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage(fun sel=>YiYV s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves)x Hist On T). }
pose proof(Yidn start s lower Code At Supply Build)as Derive.
assert(Banks:forall cut,lower<=cut ->YkM s cut L ->forall x,live_history L s x ->Yan Yaq x=true ->cut<clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x).
{ intros c Le Fuel x H On T.
apply(proj1(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x H On ltac:(lia))). }
assert(Chains:forall cut,lower<=cut ->Yq6 s cut ->forall x,live_history L s x ->Yan Yaq x=true ->cut<clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x).
{ intros c Le Prev x Hist On T.
pose proof(YVh s c L Prev)as Fuel.
exact(proj1(proj2(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x Hist On ltac:(lia)))). }
assert(Cleanup:Yida start s lower L(YhO start s bs pl rows n bo arr tx log buf msg fence first L)).
{ intros x y Prefix On Run Next Time Hist Lx Ly Past Active Arena base credit Meter Cap j Work Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Strong:clock y<clock x)by lia.
pose proof(Chains(clock y) (N.lt_le_incl _ _ Time)Past x Hist On Strong)as Store.
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&_&Layout&Residual).
assert(BW:Yidc x y).
{ refine(Yidd input ctxt s0 k lower s x y j D Layout _ _ Residual At Prefix On Run Next ltac:(lia) (proj1(proj1 Active))Clean).
- intros p w f args b ls sh C0 S A E B;exact(U p w f args b ls sh C0 S A E ltac:(lia)).
- intros tag w sp fp S B;exact(P tag w sp fp S ltac:(lia)). }
exact(Yidh bs pl rows n bo arr tx log buf msg fence first floor start x y base credit j(path_mapped _ _ _ _ M(Yck s x Prefix))Geo(proj2(proj1 Lx)) (proj1(proj2 Active)) (proj2(proj2(proj2 Active))Prefix Lx x eq_refl) (proj1(Residual s x y j At Prefix On Run Next Clean ltac:(lia) (proj1(proj1 Active))))Store(Yi0B bs tx msg fence first x(proj2(proj1 Active))) (proj1(proj1 Active)) (proj2 Ly)Meter Run Next Clean BW(Pending(clock y)x Time Strong Past Prefix On Hist Lx Active Store)). }
pose proof(YicW input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys Front U P Log After(YicX input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys U P Chains(Yicb input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path Seeds(Yicd input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first owns L D Map Sys Path TimeSys U P Query0(fun x Live=>proj1(proj1(proj1 Live))) (Yici input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path U P Seeds(Yicr input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys U P(Yidb input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path U P TimeSys Seeds(fun x Live=>ex_intro _ owns(conj(proj1(proj1(proj1 Live)))Query0))Cleanup)))))))as Debits.
assert(Move:YiZB start s lower L(YbX start)).
{ intros x y Pfx On Run Next Time Hist A B Prev _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
exact(Debits x y Pfx On Run Next Time Hist A B Prev(Banks(clock y)ltac:(lia) (YVh s _ L Prev)x Hist On ltac:(lia))). }
enough(Fuel:YkM s lower L)by exact(conj Fuel(Derive lower(N.le_refl _)Fuel)).
intros last Past On End History.
assert(Prev:Yq6 s(clock last-1)).
{ refine(YiZC input ctxt s0 k s lower L(clock last-1)D Map At U P Seed ltac:(lia)_(fun c Le F x H G T=>proj1(proj1(Banks c Le F x H G T)))Move).
intros x Prefix Guard Time.
pose proof(YiYR L s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E Live Succ];subst.
- destruct(Block s Reg)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
- exact(Block x(proj1(proj1(proj1(Succ Guard))))). }
exact(YVh s _ L Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End Qjg.
Module QcZK.
Import Qbr QiH QXe Qt4 QcWv Qbgj QdQ.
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
Import Qb3 QZ Qdw Qcw Qaa QaG Qcs QQ QaI Qb8 Qac Qb9 QJ QaW Qab QcWz Q7t Qjg QcKG QlL QcF QjV QlS QY QN Qay Qcu Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem Yidp start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)) ->forall x a ep en z result child rec parent prev pm tail,Qbr.driver_prefix head x ->L x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x ->Yl a=Yl x ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->Yl en=Yl ep ->mapped en ->YkO x en ->reached driver head Qcw.finish_body en ->Ysr x en child rec parent prev(n2w 2)pm tail ->evaluate(Qcw.finish_body,en)=(result,z) ->lower<=clock z ->forall mid,returned_deposit en en mid child pm ->YiXw en mid child rec pm bs tx msg fence first[(parent,prev)].
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev pm tail Prefix Lx((Bank&_) & (Full&Floor&Own&_) &_&Journal)Same Epi Entry Me High At(Chain&_&_&Fc&LowRec&Gap&Ahead&Fr&RoomP&_)Run Time mid Ret.
pose proof(Yck head x Prefix)as Loop.
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(ZeroX:Yj x child 160=panSem.Word(n2w 0)).
{ pose proof(proj1 Ret)as Clean.
unfold Yj in Clean;rewrite(proj1 High)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(A:YE a child)by(change(YE(Yl a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yj a child 160=panSem.Word(n2w 0))by(change(Yj(Yl a)child 160=panSem.Word(n2w 0));rewrite Same;exact ZeroX).
pose proof(eq_trans Entry(eq_trans(Yhzz a ep child(proj1 Ma)A Z Epi)Same))as Frame.
destruct(Journal Prefix Lx en Frame)as(_&_&_&_&_&_&_&Names).
pose proof(Ygs x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(proj1(proj1 Lx)))as Reg.
pose proof(proj2(proj1(Yho start x bs tx msg fence first Full Floor Own))child rec _ Chain)as Reserve.
pose proof Bank as(ev&slot&frames&root&stack&Ex&_).
pose proof(proj1 Ex)as(E&Cur&_).
unfold YE in E;rewrite(proj1 Chain)in E;injection E as<-.
rewrite(proj1(proj2 Chain))in Cur;injection Cur as<-.
pose proof(proj1(proj2 Ex))as(base&cap&top&_&_&Cursor&Limit0&_).
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ exact(conj(Yhp en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Me Reg Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Setter en At Names u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as((Move&Keep) &Preserve&Caller).
assert(Order:forall q:word 64,w2n rec<=w2n q ->Y3p u q).
{ intros q LimitQ.
destruct(proj1 Ex)as(_&_&_&base0&h&cap0&fp&sp&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
rewrite S0 in Cursor;injection Cursor as<-.
exists fp,sp;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros q Q;exact(proj2(Preserve q ltac:(lia)(Order q Q)))|].
destruct Geo as(_&_&_&Tx&_).
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|].
split;[exact Caller|split;[lia|split]].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p r[I|[]]b size Rel q Cell;injection I as<- <-.
destruct Reserve as(O&R&Seg).
assert(Old:YeP x parent b size)by(change(YeP(Yl en)parent b size)in Rel;now rewrite Frame in Rel).
destruct(Seg parent prev(or_intror(or_introl eq_refl))b size Old)as(Held&Above).
refine(Keep O(Pass O(Ya3 x en _ _ _ _ _ Frame O R))b size q Held _ Cell).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
Theorem Yidq start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)) ->Yidi start head lower L bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Owned Room Bound Geo Setter cut x Before After Past Prefix On Hist Lx Active Storage a ep en z result child rec parent prev kind pm tail Hit Same Epi Test Path Entry Here Me Links High Parent Run Time Flow Kind sn mid Reach Eq K Kid Msg Pre TimeM Ret.
pose proof(Yck head x Prefix)as Loop.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside Hit) (reached_trans _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(Yidp start head lower M Owned Room Bound Geo Setter x a ep en z(Some result)child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia)mid Ret).
Qed.
End Driver.
End QcZK.
Module QcZL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPR SiteTracker QE7 QeN QEQ Qr6 Qjk Qzs Qao QN QT QJ QU.
Open Scope N_scope.
Import QTG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QiV Qc1.
Lemma Yidr {F}(en sn:state 64 F)rec child parent prev kind message:lreach(Yh guestFn_finish_child)en YcA sn ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yjd en rec parent prev kind message ->Ya sn(strlit "child")child/\Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")message.
Proof.
intros R Cur Act(_&_&Tag&Msg).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)en)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)en bd en)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcA<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfrv _ _ _ NW Rl)as ->.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals en)(strlit "ev")=Some v0)in Ev0;rewrite Act in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?st _=Some _=>assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec 16 kind v2 H Tag Ev2)as K;subst v2;clear H end.
lazymatch type of Ev3 with eval ?st _=Some _=>assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st rec 40 message v3 H Msg Ev3)as Q;subst v3 end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- exfalso;refine(Yfrt _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End QcZL.
Module Q6b.
Import Qcq Qbl Qls Qau QcI QjC QtI QHa QfK Qoo QcT Qah Qql Qgy Qbm Qfd Qeq QgS QkG Qad QWJ QL4 QXQ QxV Qfr QlQ Qet QaF QwR QbO QbF Qbd Qai QY QG QfS Qt8.
Import BBCopy QbI QaI.
Import QeR Qbf QgP Qjr Qat QT QU Qao QaU Qkt Qtp QS2 QdN QAF QQ QWQ QRJ Qe8 Qac Qjo Qos QJ Qab Qaj QlN QN Qak QOG QZ Qaa.
Import Parameters.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QeR Qjr Qat QfK QZ QT QU Qoo Qcq Qaa Qao QcT Qah Qql Qgy QaU Qbm QP8 Qkt Qtp QsJ QdN QQ QbO Qfd Qac Qai QJ Qeq QgS Qbl QY Qls QN QkG Qau QG QcI Qad Qab QHa QfJ QjC.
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
Import Qjr QbZ QaF Qao QbI Qah Qkt QdN QQ QbO Qbd Qe8 Qac Qai QJ QY QN QG QHa QWJ QW0 QOG QP8 Q3a QT1.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yids ev i:YH ev ->i=32 \/i=64 \/i=192 \/i=112 ->YNz ev(ev+n2w i)%w.
Proof.
intros(_&Hi&_)I;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=240 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
Lemma Yidt {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj t ev i=Yj s ev i)) \/exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yit body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y3P s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yids ev i Fr I). }
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YXn body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YhE o z t ev rec Ft Iz)|intros i I;unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yyp s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsD(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZG s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y1L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTw _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YhE o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yidu {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(YnQ 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdDp(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;apply Mem;left;pose proof(proj2(Yids ev i Fr I));lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(YfxC s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yyp s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsD(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZG s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y1L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTw _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yfdm s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YhE o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yidv {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj t ev i=Yj s ev i)) \/exists u last w,reached body start q u/\mapped u/\Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiAl o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;refine(reader_invocation body start(fun u=>Yj u ev i=Yj s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YT6 o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|intros i I;unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeh _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:Yyp s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTw _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YT6 o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma Yidw {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c:mapped s ->Yoz o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxW,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgDw en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
Theorem Yidx input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Ykl(panLang.Seq YxW(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YtU 3)T=true ->reached QG.entry_call start fb h ->Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->YdH h ev ->Yie h t ev rec.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:Yie h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(Yidt _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done&K)|(u1&l1&S1&M1&B1&K1&R1&F1)].
{ exact(YqE h h t ev rec Mh(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(Yny h l1 t ev rec(f_equal(@Yx _)F1)).
pose proof(YqE h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(Yidu _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&K2&A2&_&R2&F2).
apply(Yny h l2 l1 ev rec(f_equal(@Yx _)F2)).
pose proof(YqE h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(Yidv _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done&K)|(u3&l3&c&S3&M3&B3&K3&Loc3&R3&F3)].
{ exact(YqE h u2 l2 ev rec G2(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(Yny h l3 l2 ev rec(f_equal(@Yx _)F3)).
pose proof(YqE h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Fee:Yel(effect_function YtU 2)Ykl=true)by(vm_compute;reflexivity).
assert(Ch:Yel(effect_function YcP 2)Ykl=true/\ keeps_local(strlit "addr")Ykl=true/\keeps_local(strlit "c")Ykl=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YHf h u3 l3 ev rec G3(YEn Ykl u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
destruct(YiAs u3 u4 h ev rec Ykl 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&_).
pose proof(YHf h u3 u4 ev rec G3(YEn Ykl u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(YrG Ykl u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Ykl u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Ykl,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(Ykl,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
destruct(YiAt u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
pose proof(Yidw u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:Yie h u5 ev rec).
{ apply(YqE h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yny h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(YhE h u5 en ev rec eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yec en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfxR input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:Yie h z ev rec).
{ apply(YqE h en z ev rec(Yny h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(Y5i input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycr u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(Yny h z u6 ev rec eq_refl Z)as G6.
exact(YHf h u6 last ev rec G6(YEn T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
Theorem Yidy(op:account_operation)input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->(op=ReadBalance \/op=ReadHash) ->eval s Yar=Some(ValWord(YTp op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaB s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YTo s ev rec ->YdH s ev ->YdL s t ev rec/\YdH t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
split.
{ destruct Which as[->| ->].
- exact(proj1(YiAw input ctxt s0 k lower s t ev rec 49 D U P Root(or_introl eq_refl)Fetch Run Low St Pb Fr Gap Head)).
- exact(proj1(YiAw input ctxt s0 k lower s t ev rec 63 D U P Root(or_intror eq_refl)Fetch Run Low St Pb Fr Gap Head)). }
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&LF&LH).
assert(Route:exists cost,Yf6(YTp op)dispatcher=Some(cost,Some(Yki(YekP op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(YekP op)=Some([],(Yh(YgE0 op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YPt _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(YTp op))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Action:forall z r,evaluate(dispatcher,YaY s(YTp op))=(r,z) ->Yah r ->Yie s z ev rec).
{ intros z r Step Good.
refine(YzH(YaY s(YTp op))z _ _ _(fun x=>Yie s x ev rec)r Route(Yxk _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq C;exact(Yny s x y ev rec Eq C).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct Which as[->| ->].
+exact(Yidx input ctxt s0 k _ YCb h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tail_meter_checks)Site Bh U P Body Flow Time Al).
+exact(Yidx input ctxt s0 k _ Qjr.hash_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tail_meter_checks)Site Bh U P Body Flow Time Al). }
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap Action Run)as((_&A) &B).
exact(conj A B).
Qed.
End Q6b.
Module QsR.
Import QT Qh0 Qmj Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QaI QJ Qa5.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa5 Qas QkI QaF Qab QgA QfJ QmF Qe5 Qa3 Qb9 Qbr Qcn Qap QaA QaR QbU Qam QgD Qet Qkn.
Import QcM BBCopy.
Import Qh0 Qmj QeD Qe4.
Import SourceSemantics Parameters.
Import Qe5 Qh2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Y36(start:state 64 HostMemory.HostMemory)lower(Kind:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Yq6 head(clock y) ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->forall j,source_work YF YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->YCa y base/\YFK x y credit.
Definition Yv5 v(s t:state 64 HostMemory.HostMemory)j:= ~YbE s t j/\exists pc(b:word 8),w2n b=v/\ eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ysw s b/\~Ysj s b.
Theorem Yidz start lower:Y36 start lower(fun s t j=>YbE s t j) -> (forall v,List.In v YfP ->Y36 start lower(Yv5 v)) ->YiOh start lower.
Proof.
intros Clean Writers head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Pending.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)].
- exact(Clean head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Done).
- apply(Writers(w2n b)In head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work).
split;[exact NC|exists pc,b;auto 8].
Qed.
End QsR.
Module Q2S.
Import QD2 Ql8 QRs QBW QbRT Qa3 QfS Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao Qaa FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Ql8 Qj6 Qke QT QN QU QaP Qao.
Import Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP Ql8 QBW QRs QiV.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs Qa3 QCy Qcw QAm.
Import Qsd FrameIterationWork Qa5 Qbr QaR QjP QoW.
Import QhE QaG Qau Qae Qet QbO QbF QfS.
Import BBCopy QaI.
Import Qat QT QU Qao QQ QJ Qab QN Qaa.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QT QU Qaa Qao QQ QbO QJ QN Qau Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qao QaG QQ QbO Qji QJ QN QW0 QT1 QT Qh0 QU Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa5 QaG QkI Qaa Qab QgA QfJ QmF Qae Qa3 Qbr QaR Qet Qkn.
Import QQ BBCopy.
Import Qh0.
Import SourceSemantics Parameters.
Import BBPc Q50 QT1 QW0.
Import QbsW.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Lemma Yie0 {F}(s:state 64 F)parent P:YH parent ->Yje s parent P ->Yje s parent(Yh6p parent).
Proof.
intros(_&Roof&_)(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Below&_).
change(w2n parent+280<=2965299200)in Roof.
exists l,data,count,cap;repeat(split;[assumption|]).
intros a A Cell.
assert(High:w2n parent<=w2n a)by(destruct A as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Cell as[(i&I& ->)|Span];[|lia].
rewrite Yo in High by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
Qed.
Lemma Yie1 {F}(s t:state 64 F)parent child hp P:mapped s ->YH parent ->w2n child+280<=w2n parent ->YE s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=scratchStart ->Yje s parent P ->Yvy s(Yh6p parent) ->evaluate(Ydl,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Gap Ev Ch Hp Hi Log Union Run.
pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Where:forall a,Yh6p parent a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yh6q s t parent child hp M Fr Gap Ev Ch Hp Hi _(or_introl eq_refl)_(Yie0 s parent P Fr Log)Union Run).
- intros a A;right;specialize(Where a A);lia.
- intros a A Eq;specialize(Where a A);subst a.
rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q2S.
Module Q3O.
Import Qaz3 QUk QT8 Qaki QSB QPR Qto QE7 Quz Qzs QA9 QTG Qau QD2 QRs QbRT Qa3 Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QCh QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT QN QQ QZ Qfx QaG QaI QJ Qa5 Qap QaA QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Qad Q2i QQ3 Qcd QcK.
Import QCh QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Quz Qzs QA9 Qto Qj6 Qke QT QN QU Qcd QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qap QaA.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs Qcd.
Import QbY QuP QE7 QUk.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP Qto Quz QRs QiV.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs Qa3 QA9 QCy Qcw QAm.
Import QgG FrameIterationWork Qa5 Qbr QaR QaA Qap.
Import QhE QaG Qau Qae Qad Qet QbO QbF.
Import BBCopy QaI.
Import Qat QT QU Qao QQ QJ Qab QN QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QZ QT QU Qao QQ QbO QJ QN Qau Qad Qab QfJ.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qao QaG QQ QbO QJ QN QW0 QT Qh0 QU Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaI QJ Qa5.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa5 Qjv QaG QkI QZ Qab QgA QfJ QmF Qae QgG Qa3 Qbr Qap QaA QaR Qet Qkn.
Import QQ BBCopy.
Import Qh0.
Import SourceSemantics Parameters.
Import BBPc QW0.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma Yie2 {F}(s t:state 64 F)child p:mapped s ->Ya s(strlit "child")child ->YH child ->YH p ->w2n child<=w2n p ->YqJ s child ->evaluate(Yir,s)=(None,t) ->forall i,i<=280 ->Yj t p i=Yj s p i.
Proof.
intros M Ch Fc Fp Le Ready E i Small.
destruct(YaD YF Yir s)as(k&W).
destruct Ready as[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
- destruct(YeWH s t child k M Ch A B E W)as(_&Mem&_).
unfold Yj;apply Mem.
- pose proof Fc as(_&RoofC&_);change(w2n child+280<=2965299200)in RoofC.
destruct(YeWJ s t child hp a b k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away E W)as(_&_&_&Write).
unfold Yj;apply Write;intros[In|In]; [apply(YeWK s hp a AR)in In|apply(YeWK s hp b SR)in In];rewrite(frame_offset p i Fp Small)in In;lia.
Qed.
  Lemma Yie3 {F}(s t:state 64 F)parent hp ew:mapped s ->YE s parent ->YH parent ->Yj s parent 216=panSem.Word(n2w 0) ->Yn s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Ypv,s)=(None,t) ->forall i,i<=280 ->~List.In i[144;152;216] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ev Fr R216 Hp Hpl Emp E i Small Out.
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfRE;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
unfold Yj.
destruct(Ydeg s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcMw s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YUs s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Yddx s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yy)with scratchStart in Span;lia|exact Away].
Qed.
End Q3O.
Module QcZM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu Qab QJ Qaf QG QN QT QcK QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaqp QwG Qcw FrameIterationWork.
Import QaX Qr6 QbG QrP.
Import asm.
Import lemmas.
Import QaNg QKQ QQq Qao.
Local Definition Yie4:=match Yh guestFn_create_finish with|Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Local Definition Yie5(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "stored_code") &&bool_decide(f=strlit "alloc") |_=>false end.
Local Definition Yie6:=[seq_second;binding_tail;seq_second;seq_second].
Local Example size_route:unique_route Yie6 Yie5 Yie4 YEI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yie7 {F}(start c:state 64 F):code start=Yi ->reached QG.entry_call start YEI c ->exists n,Ya c(strlit "n")n/\w2n n<=65536.
Proof.
intros C At;destruct(YeO _ _ _ _ start c size_route C At)as(x&Hit&q1&a& [= <-] &E1&q2&b& [= <-] &E2&q3&d& [= <-] &E3&q4&e& [= <-] &E4&_& ->).
destruct(seq_child_cases _ _ _ _ _ E1)as[(Bad&_)|(_&Gate)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad&_)|(_&Reg)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Bank)];[discriminate Bad|].
rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate.
destruct(FLOOKUP(locals x)(strlit "n"))as[[[n]| |]|]eqn:Nx;try discriminate Gate.
cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 65536:word 64))with 65536 in Gate.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
{ cbn iota in Gate;rewrite(evaluate_eqn(Raise _ _))in Gate;cbn[evaluate_body eval]in Gate;destruct(FLOOKUP _ _)in Gate;try destruct(_&&_)%bool in Gate;discriminate Gate. }
cbn iota in Gate;rewrite(evaluate_eqn panLang.Skip)in Gate;injection Gate as<-.
exists n;split;[|exact Small].
unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Bank I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymr(strlit "n")q eq_refl _ _ _ Reg I)end.
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ Hit).
destruct(YcSm _ _ _ _ _ _ _ _ E2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
- exfalso;pose proof(Yeca _ _ _ _ _ _ Cx Entry)as Wrong;vm_compute in Wrong;discriminate.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx.
Qed.
End QcZM.
Module QcZN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qao Qbs QJ QN QT QFK Qvy.
Import QbRB QQq Qbf ProtectedGlobal QhF Qa2 QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Definition deposit_leaf(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") &&bool_decide(p=YEI)|_=>false end||arithmetic_read_only(arithmetic_reader 5)p.
Local Definition deposit_fn f:=YpT f||arithmetic_reader 5 f.
Local Example deposit_checked:Qdu.Ye9 deposit_leaf deposit_fn body=true.
Proof. vm_compute;match goal with|-context[?d(?l= ?r)]=>destruct(d(l=r));[reflexivity|congruence]end. Qed.
Local Example install_keeps_ev:call_global_check(strlit "ev")(enabled Yg65)YEI=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
End QcZN.
Module QcZO.
Import Q84 QWP QPR Qto QE7 Qye Quz Qzs QA9 QC0 Qcp QTG Qau QD2 Ql8 QRs QBW QbRT Qa3 QfS Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import Qmn QdO Qef.
Import QgT RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaY QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao Qaa FrameIterationWork QeR.
Import Qer Qcw QaU Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Quz Qzs Ql8 QA9 QC0 Qcp Qto Qj6 Qke QT QN QU QaP Qao.
Import Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU Qmn QdO.
Import QeR Qef Qul PlacedSites.
Import QgT Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QaY QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs Qmn QgT QdO.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qye SiteTracker QbR1 ProtectedGlobal.
Import QaP Qto QHU Quz Ql8 QBW QRs QiV Qcp.
Import Qeg.
Import Q73 QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs QWP Qa3 QA9 QCy Qcw QAm QaY.
Import Qsd FrameIterationWork Qa5 Qbr QaR QjP QoW.
Import QhE QaG Qau Qae Qet QbO QbF QG QfS.
Import BBCopy QaI.
Import QeR Qat QT QU Qao QaU QQ QJ Qab QN QZ Qaa.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QeR QaU Qau Qao QbO Qji QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QaG QkI QZ Qaa Qab QgA QdO QfJ Qcp QmF Qae Qa3 Qbr QaR Qet Qkn.
Import QQ BBCopy.
Import Qh0.
Import BBPc Q50 QT1 QW0.
Import QbsW Q2S.
Import Parameters.
Import SourceSemantics.
Import QeR QgT Qye QaU QaY QWP Qzs QdO Qef QJ QB8 Qmn Qzw QbsW QbOW Ql8 Qcp Q84 QbsJ QbsK Qbgd Q9c Qbiu Qat QHU QZ QT QA9 QU QC0 Qaa Qao QaG QQ Quz QN Qa3 QfS Qab.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QbsW QbsK Q9c Qbiu Qat QZ QA9 QU QC0 Qye Ql8 Qao QQ Qzs QN QfS Q84 QbsZ Qa3.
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
Import QHU QZ QT QU Qaa Qao QaG QQ Quz QN Qa3 QfS Qa6.
Import asm.
Import alignment.
Import Q2S Q3O.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yie8(s:S)parent prev:=Ya6 s parent prev/\YlW s parent prev/\Yj s parent 216=panSem.Word(n2w 0) /\ exists hp,Yn s hp/\w2n hp<=scratchStart.
Lemma Yie9(s t:S)parent prev:YRA s t ->(forall i,List.In i[8;16;216;232] ->Yj t parent i=Yj s parent i) -> (exists hp,Yn t hp/\w2n hp<=scratchStart) ->Yie8 s parent prev ->Yie8 t parent prev.
Proof.
intros K Cells Heap((Ev&Cur& (ew&Emp) & (base&sp&cap&fp&top&B&H&C&Size&Lim&Low&Gap&T&Fp&Rest)) &Bank&Zero&_).
split;[split;[exact(YJc s t parent K Ev)|split;[|split]]|split;[|split;[rewrite Cells by(cbn;tauto);exact Zero|exact Heap]]].
- rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
- exists ew;exact(YfRZ s t ew K Emp).
- exists base,sp,cap,fp,top;rewrite !Cells by(cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto)).
exact(conj B(conj H(conj C(conj Size(conj Lim(conj Low(conj Gap(conj T(conj Fp Rest))))))))).
- refine(YAb s t parent prev _ Bank).
intros i I;apply Cells;cbn in I|-*;tauto.
Qed.
Lemma YieA(s t:S)ev rec r:mapped s ->YH ev ->YE s ev ->Yg1 s ev ->YlW s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall i,i<=280 ->i<>16 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest) (Fit&Side)Width Run Flow i Small Other.
unfold YiV,Ybk in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yj;apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ymu;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YieB(s t:S)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->YlW s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=280 ->i<>16 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YieA en z ev rec _ M Fr Ev Stack Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YieA en z ev rec _ M Fr Ev Stack Bank Width Body eq_refl).
Qed.
Theorem YieC(s t:S)p parent prev r: (p=YA1 \/p=YuQ) ->mapped s ->YH parent ->Yie8 s parent prev ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=280 ->~List.In i[16;144;152;216] ->Yj t parent i=Yj s parent i.
Proof.
intros Q M Fr Ready Run Flow i Small Out.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof Ready as((Ev&Cur& (ew&Emp) &Stack) &Bank&Zero& (hp&Hp&Hi)).
pose proof(Yie3 s u parent hp ew M Ev Fr Zero Hp Hi Emp Data)as Keep.
pose proof(pre_keys Ypv s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
assert(Su:Ya6 u parent prev/\YlW u parent prev).
{ split.
- split;[exact(YJc s u parent K Ev)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfRZ s u ew K Emp)|]]].
destruct Stack as(base&sp&cap&fp&top&Rest);exists base,sp,cap,fp,top.
rewrite !Keep by(first[lia|cbn;lia]).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest.
- refine(YAb s u parent prev _ Bank).
intros j J;apply Keep;cbn in J|-*;lia. }
transitivity(Yj u parent i);[|apply Keep;[exact Small|cbn in Out|-*;tauto]].
pose proof(YI _ _ _ _ Data M)as Mu.
destruct Q as[->| ->]; [change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];exact(YieB u t _ parent prev r Mu Fr(proj1 Su)(proj2 Su)Push Flow i Small(fun Eq=>Out(or_introl(eq_sym Eq)))).
Qed.
Lemma YieD {F}(s t:state 64 F)p: (forall i,List.In i[64;192] ->Yj t p i=Yj s p i) ->spendable t p=spendable s p.
Proof. intro H;unfold spendable,Ybk;rewrite !H by(cbn;tauto);reflexivity. Qed.
Theorem YieE(s t:S)child parent prev r:mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Yie8 s parent prev ->YqJ s child ->evaluate(Yke,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ch Fc Fr Gap Ready Roll Run Flow;rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Back&After).
pose proof(YI _ _ _ _ Back M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(Yie2 s a child parent M Ch Fc Fr ltac:(lia)Roll Back)as KeepP.
pose proof(Yie2 s a child child M Ch Fc Fc ltac:(lia)Roll Back)as KeepC.
pose proof(pre_keys Yir s a None(proj1 M)ltac:(cbn;tauto)Back)as Ka.
pose proof(pre_keys YoL a c None(proj1 Ma)ltac:(cbn;tauto)Account)as Kc.
pose proof(proj1(proj1 Ready))as Act.
pose proof(YJc s a parent Ka Act)as Aa.
assert(KeepA:forall i,i<=280 ->~List.In i accounting_slots ->Yj c parent i=Yj a parent i).
{ intros i Small Out;unfold Yj;apply(YNn a c parent None(proj1 Ma)Aa Account).
intros j J;apply YfRE;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
assert(Rc:Yie8 c parent prev).
{ refine(Yie9 s c parent prev(YfRY s a c Ka Kc)_ _ Ready).
- intros i I;rewrite KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
- destruct Ready as(_&_&_& (hp&Hp&Hi));exists hp;split;[|exact Hi].
unfold Yn in*;rewrite(YfRX YoL a c None(proj1 Ma)(or_intror eq_refl)Account), (YfRX Yir s a None(proj1 M)(or_introl eq_refl)Back);exact Hp. }
pose proof(YieC c t YA1 parent prev r(or_introl eq_refl)Mc Fr Rc End Flow)as KeepT.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXs s a _ _(Var Local(strlit "child"))child _ Fn Ch Back)as(ret&last&Body& ->);exact Ch. }
split.
- pose proof(Yh6N a b c parent child Ma Fr Aa Na Gap Merge Refund)as H.
rewrite(YieD s a parent)in H by(intros i I;apply KeepP;cbn in I;lia).
rewrite(YieD s a child)in H by(intros i I;apply KeepC;cbn in I;lia).
rewrite(YieD c t parent)by(intros i I;apply KeepT;cbn in I|-*;lia);exact H.
- intros i I;rewrite KeepT,KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
Qed.
  Definition YieF(s:S)parent P:=Yje s parent P/\Yvy s(Yh6p parent) /\ forall a,evaluate(Ydl,s)=(None,a) ->parent_fields s a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart.
Lemma YieG(s c:S)child parent prev P:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->Yie8 s parent prev ->YieF s parent P ->evaluate(Ydl,s)=(None,c) ->mapped c/\Yie8 c parent prev/\spendable c parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yj c parent i=Yj s parent i.
Proof.
intros M Ch Fr Gap Ready(Log&Union&Fields)Run.
destruct(Fields c Run)as(Keep&Heap).
pose proof Ready as((Act&_) &_&_& (hp&Hp&Hi)).
split;[exact(YI _ _ _ _ Run M)|split;[|split]].
- refine(Yie9 s c parent prev(pre_keys Ydl s c None(proj1 M)ltac:(cbn;tauto)Run)_ Heap Ready).
intros i I;apply Keep;unfold YBe;cbn in I|-*;tauto.
- exact(Yie1 s c parent child hp P M Fr Gap Act Ch Hp Hi Log Union Run).
- intros i I;apply Keep;unfold YBe;cbn in I|-*;tauto.
Qed.
Theorem YieH(s t:S)child parent prev P r:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->Yie8 s parent prev ->YieF s parent P ->evaluate(YlQ,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yj t parent i=Yj s parent i.
Proof.
intros M Ch Fr Gap Ready Site Run Flow;unfold YlQ in Run.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
destruct(YieG s c child parent prev P M Ch Fr Gap Ready Site Merge)as(Mc&Rc&Pay&Buf).
pose proof(YieC c t YuQ parent prev r(or_intror eq_refl)Mc Fr Rc Tail Flow)as Keep.
split.
- rewrite(YieD c t parent)by(intros i I;apply Keep;cbn in I|-*;lia);exact Pay.
- intros i I;rewrite Keep by(cbn in I|-*;lia);exact(Buf i I).
Qed.
End QcZO.
Module QcZP.
Import QD2 Q8Z QRs Q4Y QbRT Qa3 Qj6 Qdu QG QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN Qao QaI FrameIterationWork QJ Qab.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV QbRb.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qer QaX Qom QaMh Qzs Qa3 QCy Qcw QAm.
Import FrameIterationWork Qa5 Qbr QaR.
Import QhE Qau Qet QbO QbF QG.
Import BBCopy QaI.
Import Qat QT Qao QJ Qab QN.
Import Base.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qau QbO.
Import Qat QG QaI.
Import FrameIterationWork.
Import Qa5 QkI Qab QgA QfJ QmF Qbr QaR Qet Qkn.
Import BBCopy.
Import Qh0.
Import BBPc QW0.
Import Qxk QT Qao QJ QN Qa3.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qxk QT Qao QN Qa3.
Import SourceSemantics Parameters.
Import QT QJ Qab QN.
Import words alignment.
Import QG QT QN QJ Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import QbJ QaN Qab QqB Qbb.
Import QaT Qha Qa7 Qao Qeg.
Import Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr QaX Qcw Qeg.
Import SourceSemantics.
Import Q73.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation root:=QG.entry_call.
    End QcZP.
Module QAZ.
Import QaP Qag.
Import QPR Qto SiteTracker QE7 QeN Qr6 Qjk QsH.
Import QTG.
Import Qzw QbOW Qcp Qbgd Qn2 QbsW QbsK Q9c Qbiu QA9 QC0 Qye Qzs Q84 QbsZ Qbc8 QXn Qa6 Q2S QD2 Q8Z Ql8 QRs QBW Q4Y QbRT Qa3.
Import QgG Qsd FrameIterationWork Qa5 Qbr QaR QjP QoW.
Import QhE QaG Qau Qae Qet QbO QbF QG QfS.
Import BBCopy QaI.
Import Qat QT QU Qao QQ QJ Qab QN QZ.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qau QbO Qji.
Import Qat.
Import Qa5 Qjv QnS QkI QgA QfJ Qcp QmF QgG QpW Qbr QaR Qet Qkn.
Import BBCopy.
Import Qh0.
Import BBPc Q50 QT1 QW0.
Import QbsW Qxk Qa3 QfS QsH QXn Qjk QG QT QN QJ QQ QU Qof QUp QZ QaP Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp.
Import QaG FrameIterationWork Qfx.
Import QaT QTO Qf1 QbJ Qav QaN Qab Qae QqB Qbb.
Import QaT Qha Qa7 Qeg.
Import QcZN Qbs Qae Qbsb.
Import QbsM QZ QsH Qag QU QXn Qcl Qr6 Qye Qao QaG QKU QQ Qab QN QcE.
Import SourceAllocation.
Import QbsM Qbge Q9c Qbiu Qat QZ Qcw QQ QbRh QP5 Qab Qa3 QfS QcWq Ql8 Qye Qzs Qao Qr6 QU Qn2 Qcp QaP QXn Qbc8 Qbsa QbsN QcWr Qbgf Qjk QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT.
Import Qcd QN QT QJ Qav Qk5 SiteTracker QaG.
Import QTB.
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
Import QaG QJ QN QT Qao Qcd QQ ProtectedGlobal Qag QcK Qj6 Qcl SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QG QpX.
Import QRT QQ3 QyY QaG QU QN QT QQ QZ ProtectedGlobal Qat Qcd Qae Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN Qav Qag Qch QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ.
Import Qcd QcP RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Qae Q2i QQ3 Qcd QcK.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Qzs Ql8 QA9 QC0 QZ QsH Qao QaG QQ Qcp Qae QN QT QJ QU Qab Qag.
Import Qto Qj6 Qke Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qcd QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal Qae.
Import Qul PlacedSites.
Import QcP Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qk5 Qgq Qof QhK QIc QKG QKo QbJ QcE QrT Qcl QDB QwG QDv QGM.
Import QCH QJm Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg Qav.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs Qcd.
Import QbY QuP QA9 QcE QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qye QsH SiteTracker QbR1 Qzs ProtectedGlobal.
Import QaP Qto Ql8 QBW QRs QiV Qcp Qav.
Import Qeg.
Import Q73 Qae QcP QbRb Qbr QaR Qag Qcl QaI QbF Qa3 QaG QU QO2 QPC Qof Qsu QbJ Qao QBm QQ.
Import Qr6 Qj5 QUU Qjk QEN Qada.
Import FrameIterationWork Qa5 QZ Qab Qcw Qer QJ QN QG QT.
Import QaX.
Import ffi.
Import QT QN Qom QaMh Qzs QQ Qao Qa3 QZ QA9 Qjk Qch QCy Qcw QAm QcP QJ QbLX Qk5 Q2S QcZO QcZP.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
  Lemma YieI {F}(s:state 64 F)(P Q:word 64->Prop): (forall a,Q a ->P a) ->Yvy s P ->Yvy s Q.
Proof.
intros Sub Sites en dst src R D Src;destruct(Sites en dst src R D Src)as[Z|[Upd|[(c&Fc&Sm&Low)|(ok&on&oo&oc&sz&st&Rd&Hi)]]].
- left;exact Z.
- right;left;intros u key val Ru T K V;destruct(Upd u key val Ru T K V)as[(ks&stride&nodes&rt&live&tag&A1&A2&A3&A4&A5&A6&A7&A8)|Free].
+left;exists ks,stride,nodes,rt,live,tag.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7 _))))))).
intros leaf Lf Pth;destruct(A8 leaf Lf Pth)as(NZ&Same&Acc).
exact(conj NZ(conj Same(fun a A=>Acc a(Sub a A)))).
+right;intros z rv Run;destruct(Free z rv Run)as(W&Dis&Wr);exists W;split;[intros a A B;exact(Dis a(Sub a A)B)|exact Wr].
- right;right;left;exists c;split;[exact Fc|split;[exact Sm|intros a A;exact(Low a(Sub a A))]].
- right;right;right;exists ok,on,oo,oc,sz,st;split;[exact Rd|intros a A;exact(Hi a(Sub a A))].
Qed.
  Definition YieJ(p:prog 64):bool:=match p with|Call _ f _=>Ydx[strlit "incorporate_child_on_success";strlit "create_finish"]f|DecCall _ _ f _ _=>Ydx[strlit "incorporate_child_on_success";strlit "create_finish"]f|_=>false end.
Definition return_mark(p:prog 64):bool:=existsb YieJ(subs p).
Definition YieK:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_finish_child)).
Example finish_lexical_scope:forallb(YaG return_mark(Ydx YieK))(functions guestAst)=true/\ forallb(YaG(fun _=>false)(Ydx YieK))(functions guestAst)=true/\ excludes_site(fun _=>false)(Ydx YieK)(Yh guestFn_finish_child)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YieL {F}(en u:state 64 F)q:code en=Yi ->reached Qcw.finish_body en q u ->return_mark q=true ->lreach(Yh guestFn_finish_child)en q u.
Proof. destruct finish_lexical_scope as(M&C&B);exact(YOy _ _ _ _ _ _ M C B). Qed.
Example YieM:return_mark Ydl=true/\return_mark Yef=true/\ return_mark YcA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma merge_entry {F}(s t:state 64 F):evaluate(Ydl,s)=(None,t) ->exists args body ls rt,QJ.entry_call s(strlit "incorporate_child_on_success")args body ls rt.
Proof.
intro Run;unfold Ydl in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|].
exists[Var Local(strlit "child")],p,ls,sh,vs;split;[exact A|split;[exact L|now apply N.eqb_neq]].
Qed.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yj t parent i=Yj s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yl t=Yl s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma YieN(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) -> (forall u,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->evaluate(YAi,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->Good u) ->evaluate(Yjz,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YUY=Some(ValWord(n2w 1)))by(unfold YUY;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yjz Yef]iota beta zeta in(match Yjz with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YUY YbNo other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNo,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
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
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YAi,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm v T Choice)].
Qed.
Theorem YieO(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) ->YH parent ->YE s parent -> (forall u o,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->evaluate(YAi,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yjz,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(YieN s u child empty o K Ch Empty Flag(fun z T R=>Arms z o T R F)B F). }
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh6T parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
Lemma YieP {F} p0(start u:state 64 F)empty:reached p0 start Yef u ->Ya u(strlit "kind")(n2w 2) ->FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty) ->eval(set_var(strlit "empty")(ValWord empty)u)(Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->reached p0 start Ydl(set_var(strlit "empty")(ValWord empty)u).
Proof.
intros At K E T.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval u YUY=Some(ValWord(n2w 1)))by(unfold YUY;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ A0(branch_run YUY _ _ u _ G))as A1.
change(reached p0 start YbNo u)in A1;rewrite(proj1 create_choice_shape)in A1.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run _ _(Var Global(strlit "evm_empty"))_ u(ValWord empty)E eq_refl))as A2.
rewrite(proj2 create_choice_shape)in A2.
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ T))as A3.
change(reached p0 start YAi(set_var(strlit "empty")(ValWord empty)u))in A3.
rewrite create_success_structure in A3;exact(reached_child _ _ _ _ _ _ A3(seq_left_run _ _ _)).
Qed.
  Lemma YieQ(s t:St)child parent prev hp P r:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ya6 s parent prev ->YlW s parent prev ->Yn s hp ->w2n hp<=scratchStart ->Yje s parent P ->Yvy s(Yh6p parent) -> (forall a,evaluate(Ydl,s)=(None,a) ->parent_fields s a parent) ->evaluate(YAi,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Ch Fr Gap Low Room Stack Bank Hp Hi Log Union Fields Run Flow;rewrite create_success_structure in Run.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
pose proof(Fields c Merge)as Keep;pose proof(YI _ _ _ _ Merge M)as Mc.
pose proof(pre_keys Ydl s c None(proj1 M)ltac:(cbn;tauto)Merge)as K.
pose proof(Yie1 s c parent child hp P M Fr Gap(proj1 Stack)Ch Hp Hi Log Union Merge)as Pay.
destruct Stack as(Act&Cur& (ew&Emp) & (base&sp&cap&fp&top&Rest)).
assert(Stc:Ya6 c parent prev).
{ split;[exact(YJc s c parent K Act)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfRZ s c ew K Emp)|]]].
exists base,sp,cap,fp,top;rewrite !Keep by(unfold YBe;cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest. }
assert(Bc:YlW c parent prev).
{ refine(YAb s c parent prev _ Bank);intros i I;apply Keep;unfold YBe;cbn in I|-*;tauto. }
pose proof(creation_result_slots c t parent prev r Mc Fr Stc Low Room Bc Tail Flow)as Slots.
rewrite(YieD c t parent)by(intros i I;apply Slots;cbn in I|-*;tauto);exact Pay.
Qed.
Lemma scratch_order_up a b gs:a<=b ->Yek a gs ->Yek b gs.
Proof. intros Le(fp&sp&F&T&A&B);exists fp,sp;split;[exact F|split;[exact T|lia]]. Qed.
End QAZ.
Module QJQ.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QOh Qbgf QbsN QbsM QbsW Q9c Qbiu QH4 QiV QZ QsH QT Qs2 QA9 Qag QcP QU QSw QMK QGI QbAW Q37 QD2 Q8Z QvN QC0 Qjk Qcl Qcw Qr6 QAm Qye Ql8 Qc1 Qaa Qao Qam QbR QaG QrP QaP QbRU QAD Qbr QQ QbO QbRh QP5 Qef QAZ QcZO Qjx QlG QRs QBW Qwk Qac QbAQ Qto Qbn Q85 Qcp QbAG QJ Qab QcQk Qbv Q4Y QB8 Q4P QmX QyY QN QCC QbAX Qkc SiteTracker QG Qa3 QfS QmS QPw Qbc8 Qae Qba Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Lemma packet_deletion_origin {F}(start:state 64 F)parent hp:mapped start ->YH parent ->YE start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall entry,reached Ydl start(Seq Yo0 Yvg)entry ->forall a,YBX parent a ->memory entry a=memory start a) ->let dst:=Y8(memory start)parent 136 in Yje start parent(YyM start dst parent) ->forall keys nodes ord cap size stride,YnC start dst keys nodes ord cap size stride ->YsN dst keys nodes ord parent stride cap ->forall caller,reached Ydl start Yf7U caller ->memory caller(parent+n2w 136)%w=memory start(parent+n2w 136)%w/\ (forall a,YSc start dst a ->memory caller a=memory start a).
Proof.
intros M Fr Ev Hp Lim Pre dst Own keys nodes ord cap size stride R Order caller Call.
set(P:=YyM start dst parent).
destruct(Yf7d start caller(proj1 M)Call)as(entry&mid&At&Loop&Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7j start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yy)with scratchStart in Lim.
pose proof Order as(_&_&_&_&Top).
assert(Low:forall a,YSc start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:Yje entry parent P)by exact(Yf6H start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf7f start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yy);exact Lim)Bp ltac:(left;reflexivity)AL Owned Loop)as(_&Keep).
assert(Out:forall a,P a ->YBX parent a).
{ intros a A i I E;cbn in I;assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_&_&_&_&Check&_).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
intros a A;apply All;now right;right.
Qed.
  Theorem packet_union_paid {F}(u:state 64 F)child parent:mapped u ->YH parent ->w2n child+280<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->owned_packet u parent ->Yvy u(Yh6p parent).
Proof.
intros Mu Fr Above Act Ch Own0.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof Own0 as(tab&kk&nn&oo&cc&sz&st&Htab&R0&_).
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab kk nn oo cc sz st R0)as(hp&Ptr&Limit).
destruct(Yf7i u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
intros en dst src At D S;right;left.
destruct(Yf7Y u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfQD u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf6C u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
apply(Yf6o en tab _(fun a=>False \/w2n parent<=w2n a)).
- intros a A;right;destruct A as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- refine(Yf6s en tab keys nodes ord cap size stride parent(fun _=>False)(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+intros a[].
+intros x key val _ _ _ _ a[].
Qed.
Theorem YieR input ctxt s0 k lower(en z:St)rv child rec parent prev tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->lower<=clock z ->reached root start Qcw.finish_body en ->YFf en child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8) -> (forall x,lreach(Yh guestFn_finish_child)en Ydl x -> (exists args body ls rt,QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt) ->YE x parent ->Ya x(strlit "child")child ->owned_packet x parent) ->Yj en rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yek(w2n(rec+n2w 8)%w)(globals en) ->YaI en child rec tail ->YjS child rec tail ->evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) ->spendable z parent<=spendable en parent+spendable en child.
Proof.
intros D start Layout Low Reach EF Cr8 Union P8 Rlo Rch Ord Chain Geo Run.
destruct EF as(rd&cp&hp&ew&base&sp&cap&fp&H0&M&Ev&Cur&Mr&_&Fc&Fr&Gapc&Gap&Lowp&Placed&_&_&_&Hp&Hi&Emp&B8&B16&B232&Room1&Room2&_&Apart&_&Susp& (fp' &Fp' &Blo&Blen&Bend) &Fm&Fpl&_&_&Merge&_&_&MergeV&Roll&RollC&Logs).
pose proof Fr as(FrL&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof Fc as(FcL&RoofC&_);change(w2n child+280<=2965299200)in RoofC.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Ahead:w2n child+280<=w2n parent)by lia.
assert(Flow:(exists v,panSem.Return rv=panSem.Return v) \/exists exn,panSem.Return rv=Exception(strlit "EvmErr")exn)by(left;exists rv;reflexivity).
assert(Bank:YlW en parent prev).
{ split.
- unfold YiV,Ybk;rewrite B16,B232;exact(conj Room1 Room2).
- intros b c Hb Hc;rewrite B8 in Hb;injection Hb as<-;rewrite B232 in Hc;injection Hc as<-;exact Apart. }
assert(P216:Yj en parent 216=panSem.Word(n2w 0))by exact(proj1 Susp).
destruct(Yj en rec 16)as[kind]eqn:P16;destruct(Yj en rec 40)as[msg]eqn:P40.
assert(Link:Yjd en rec parent prev kind msg)by exact(conj Mr(conj P8(conj P16 P40))).
assert(LogOf:forall x a,lreach(Yh guestFn_finish_child)en Ydl x ->evaluate(Ydl,x)=(None,a) ->Yje x parent(Yz3 parent prev)).
{ intros x a L E;destruct(merge_entry x a E)as(args&body&ls&rt&Enter).
exact(proj1(Logs x args body ls rt L Enter)). }
destruct(classic(kind=n2w 2))as[->|NC].
2:{
destruct(Yg83 en z child rec parent prev kind msg(panSem.Return rv)ltac:(discriminate)Cur Ev Link NC Run)as(u&last&At&Eu&Cu&Chu&Ku&_&Frame&Dispatch&End&Code&Dom&_&_&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof(f_equal(@memory _ _)Frame)as Mem;change(memory u=memory en)in Mem.
pose proof(f_equal(@globals _ _)Frame)as Gl;change(globals u=globals(YfL en parent prev))in Gl.
assert(Ready:Yie8 u parent prev).
{ split;[split;[exact Eu|split;[exact Cu|split]]|split;[|split]].
- exists ew;exact(YiIx en u parent prev ew Frame Emp).
- change(Yg1(Yl u)parent);rewrite Frame.
destruct Placed as(b1&s1&c1&f1&t1&Rest);exists b1,s1,c1,f1,t1;exact Rest.
- refine(YAb en u parent prev _ Bank);intros i _;unfold Yj;rewrite Mem;reflexivity.
- unfold Yj;rewrite Mem;exact P216.
- exists hp;split;[unfold Yn;rewrite Gl;exact Hp|exact Hi]. }
assert(Rollu:YqJ u child)by exact(Yfrr en u child Mem(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Roll).
assert(Lu:lreach(Yh guestFn_finish_child)en Yef u)by exact(YieL en u _(proj1 M)At(proj1(proj2 YieM))).
assert(Pu:forall p,spendable u p=spendable en p)by(intro p;unfold spendable,Ybk,Yj;rewrite Mem;reflexivity).
set(Credit:=fun y:St=>spendable y parent<=spendable en parent+spendable en child).
change(Credit(Yl z));rewrite<-End;change(Credit last).
refine(Yh6V parent prev Gap Credit _ Qcw.finish_body en u last kind _ Mu Ku NC At Fr Eu ltac:(lia)_ Flow Dispatch).
{ intros x y Same;unfold Credit,spendable,Ybk;rewrite !Same by(cbn;tauto);auto. }
intros p v o Which J Arm Ok.
assert(Both:spendable v parent<=spendable u parent+spendable u child/\ forall i,List.In i[24;32;40] ->Yj v parent i=Yj u parent i).
{ destruct Which as[->| ->].
- exact(YieE u v child parent prev o Mu Chu Fc Fr Ahead Ready Rollu Arm Ok).
- assert(Ju:reached Qcw.finish_body en Ydl u)by exact(reached_child _ _ _ _ _ _ J(seq_left_run _ _ _)).
pose proof(YieL en u _(proj1 M)Ju(proj1 YieM))as Lx.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Mc&_).
refine(YieH u v child parent prev(Yz3 parent prev)o Mu Chu Fr Ahead Ready _ Arm Ok).
split;[exact(LogOf u c Lx Mc)|split;[exact(packet_union_paid u child parent Mu Fr Ahead Eu Chu(Union u Lx(merge_entry u c Mc)Eu Chu))|intros a Ra;exact(Merge u a Lu Mem Ra)]]. }
destruct Both as(Pay&Buf);split;[unfold Credit;rewrite !Pu in Pay;exact Pay|].
intros ->.
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ymr key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
assert(Mv:mapped v)by exact(YI _ _ _ _ Arm Mu).
assert(Av:YE v parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(p,u)(proj1 Mu)ltac:(destruct Which as[->| ->];vm_compute;reflexivity)_ _ Arm);exact Eu. }
rewrite Fm in Fp';injection Fp' as<-.
assert(Cells:forall i,List.In i[24;32;40] ->memory v(parent+n2w i)%w=memory en(parent+n2w i)%w)by(intros i I;pose proof(Buf i I)as Q;unfold Yj in Q;rewrite Mem in Q;exact Q).
refine(YfRn v parent prev(Y8(memory en)rec 80)(Y8(memory en)rec 72)Mv Fr Av _ _ _ _).
- unfold Q4P.buffer_below_rec,Y8;rewrite !Cells by(cbn;tauto).
exact(conj Blo(conj Blen(N.le_trans _ _ _ Bend Fpl))).
- unfold Ya;rewrite Words by auto;exact Size.
- unfold Ya;rewrite Words by auto;exact Off.
- destruct Susp as(_&_& [Z|Fit]);[left;exact Z|right;right].
unfold Y8 in Fit|-*;rewrite Cells by(cbn;tauto);exact Fit. }
destruct(creation_cut en z child rec parent prev msg _(proj1 M)Flow Cur Ev Link Run)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
assert(Nm:FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev"))by(unfold Ya in Ch;rewrite Ch,Ev;reflexivity).
pose proof(YieL en sn _(proj1 M)Path(proj2(proj2 YieM)))as Lsn.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Run Body))as Time.
pose proof(f_equal(@memory _ _)Eq)as MemS;change(memory sn=memory en)in MemS.
pose proof(f_equal(@globals _ _)Eq)as GlS;change(globals sn=globals en)in GlS.
assert(OrdR:w2n(rec+n2w 8)%w=w2n rec+8)by(rewrite Yo by lia;reflexivity).
assert(Keep:forall a,w2n rec+8<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory en a).
{ intros a Up Out;rewrite<-MemS.
exact(proj1(proj2(YgMf input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc Path Eq Ch K Body Time))a ltac:(lia)Out). }
assert(KeepP:forall i,i<=280 ->Yj mid parent i=Yj en parent i).
{ intros i I;unfold Yj;apply Keep;rewrite Yo by lia;lia. }
assert(Paid:spendable mid child<=spendable en child).
{ replace(spendable en child)with(spendable sn child)by(unfold spendable,Ybk,Yj;rewrite MemS;reflexivity).
exact(proj2(proj2(YgMf input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc Path Eq Ch K Body Time))). }
assert(PaidP:spendable mid parent=spendable en parent)by(apply YieD;intros i I;apply KeepP;cbn in I;lia).
destruct(Cr8 sn mid Lsn Eq Nm Body)as(PlM&_& (hm&Hm&Him) &_).
pose proof(RollC sn mid Lsn Eq Body)as RollM.
assert(Slot:Yj mid rec 8=panSem.Word prev)by(rewrite<-P8;unfold Yj;apply Keep;rewrite OrdR;lia).
destruct(Resume Slot)as(u&last&At&Eu&Cu&Chu&Ku&_&Frame&Dispatch&End&_).
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(path_mapped _ _ _ _ M Path)as Msn.
pose proof(f_equal(@memory _ _)Frame)as Mem;change(memory u=memory mid)in Mem.
pose proof(f_equal(@globals _ _)Frame)as Gl;change(globals u=globals(YfL mid parent prev))in Gl.
assert(EmpM:FLOOKUP(globals mid)(strlit "evm_empty")=Some(ValWord ew)).
{ etransitivity;[exact(Yap _ _ empty_key_call_graph(YcA,sn)(proj1 Msn)ltac:(vm_compute;reflexivity)_ _ Body)|cbn[snd];rewrite GlS;exact Emp]. }
pose proof(YiIx mid u parent prev ew Frame EmpM)as Emu.
assert(Stacku:Ya6 u parent prev).
{ split;[exact Eu|split;[exact Cu|split;[exists ew;exact Emu|]]].
change(Yg1(Yl u)parent);rewrite Frame.
destruct PlM as(b1&s1&c1&f1&t1&Rest);exists b1,s1,c1,f1,t1;exact Rest. }
assert(Banku:YlW u parent prev).
{ refine(YAb en u parent prev _ Bank);intros i I;unfold Yj;rewrite Mem;apply KeepP;cbn in I;lia. }
assert(Hu:Yn u hm)by(unfold Yn;rewrite Gl;exact Hm).
assert(Lu:lreach(Yh guestFn_finish_child)en Yef u)by exact(YieL en u _(proj1 M)At(proj1(proj2 YieM))).
set(Credit:=fun y:St=>spendable y parent<=spendable mid parent+spendable mid child).
assert(KeepCredit:forall x y:St,(forall i,List.In i[32;64;192] ->Yj y parent i=Yj x parent i) ->Credit x ->Credit y)by(intros x y Same;unfold Credit,spendable,Ybk;rewrite !Same by(cbn;tauto);auto).
enough(Fin:Credit last).
{ change(spendable(Yl z)parent<=spendable en parent+spendable en child);rewrite<-End.
change(spendable last parent<=spendable en parent+spendable en child);unfold Credit in Fin;lia. }
assert(Pu:forall x:St,Yl x=Yl u ->forall p,spendable x p=spendable mid p).
{ intros x Sx p;pose proof(f_equal(@memory _ _)Sx)as Mx;change(memory x=memory u)in Mx.
unfold spendable,Ybk,Yj;rewrite Mx,Mem;reflexivity. }
destruct(classic(Yj u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(YieO parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros y o Test Arm Ok;set(x:=set_var(strlit "empty")(ValWord ew)u)in*.
pose proof(YieL en x _(proj1 M) (YieP _ _ _ _ At Ku Emu Test) (proj1 YieM))as Lx.
destruct(Yqs Ydl YJG x y o ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)ltac:(rewrite<-create_success_structure;exact Arm)Ok)as(c&Mc&_).
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Chu).
unfold Credit;rewrite<-!(Pu x eq_refl).
exact(YieQ x y child parent prev hm(Yz3 parent prev)o Mu Cx Fr Ahead Lowp Gap Stacku Banku Hu Him(LogOf x c Lx Mc)(packet_union_paid x child parent Mu Fr Ahead(proj1 Stacku)Cx(Union x Lx(merge_entry x c Mc)(proj1 Stacku)Cx))(fun a Ra=>MergeV u(ValWord ew)a Lu Ra)Arm Ok).
- refine(Yh6W parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros x y o Same Chx Arm Ok.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Same;exact Mu).
assert(Rx:Yie8 x parent prev).
{ split;[change(Ya6(Yl x)parent prev);rewrite Same;exact Stacku|split;[change(YlW(Yl x)parent prev);rewrite Same;exact Banku|split]].
- change(Yj(Yl x)parent 216=panSem.Word(n2w 0));rewrite Same.
change(Yj u parent 216=panSem.Word(n2w 0));unfold Yj;rewrite Mem;transitivity(Yj en parent 216);[apply KeepP;lia|exact P216].
- exists hm;split;[change(Yn(Yl x)hm);rewrite Same;exact Hu|exact Him]. }
assert(Rol:YqJ x child).
{ pose proof(eq_trans Same Frame)as All.
exact(Yfrr mid x child(f_equal(@memory _ _)All)(f_equal(@memaddrs _ _)All)(f_equal(@be _ _)All)RollM). }
unfold Credit;rewrite<-!(Pu x Same).
exact(proj1(YieE x y child parent prev o Mx Chx Fc Fr Ahead Rx Rol Arm Ok)).
Qed.
End QJQ.
Module QcZQ.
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
Import Qto QBW QRs QPw QaP Qao Q84.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YieS(parent:word 64):footprint:=fun a=>(exists i,List.In i YBe/\a=(parent+n2w i)%w) \/a=(parent+n2w 88)%w.
Lemma YieT {F}(s:state 64 F)parent(P Q:footprint):(forall a,P a ->Q a) ->Yje s parent Q ->Yje s parent P.
Proof.
intros W(l&data&count&cap&A&B&C&D&E&G&H&Dis);exists l,data,count,cap.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H _))))))).
intros a Pa;exact(Dis a(W a Pa)).
Qed.
Lemma YieU parent a:YH parent ->YieS parent a ->w2n parent<=w2n a.
Proof.
intros Fr[(i&I& ->)| ->];[rewrite(frame_offset parent i Fr(YfRF i I));lia|rewrite(frame_offset parent 88 Fr ltac:(lia));lia].
Qed.
Lemma YieV parent a:YH parent ->YieS parent a ->YBX parent a/\a<>(parent+n2w 96)%w.
Proof.
intros Fr H;assert(Off:exists i,a=(parent+n2w i)%w/\List.In i(88::YBe)).
{ destruct H as[(i&I& ->)| ->];[exists i;split;[reflexivity|right;exact I]|exists 88;split;[reflexivity|left;reflexivity]]. }
destruct Off as(i& -> &I);assert(Small:i<=280)by(unfold YBe in I;cbn in I;lia).
split;[intros j J;apply YfRE;[exact Fr|exact Small|cbn in J;lia|unfold YBe in I;cbn in I,J;lia]|].
apply YfRE;[exact Fr|exact Small|lia|unfold YBe in I;cbn in I;lia].
Qed.
End QcZQ.
Module QcZR.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QOh Qbgf QbsN QbsM Q9c Qbiu QH4 QiV QZ QT QU QMK QD2 Q8Z Qcw Qr6 QAm Ql8 Qaa Qao QaG QaP QbRU Qbr QQ QbO QbRh QP5 QAZ QcZO QRs QBW Qto QbAG QJ Qab QcQk Qbv Q4Y QN Qkc SiteTracker Qa3 Qae Qba Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QJQ QfI QgR QDs QcZQ QbAN QtQ.
Definition YieW(parent prev a:word 64):Prop:=scratchStart<=w2n a/\(w2n a+8<=w2n prev+104 \/w2n parent<=w2n a).
Lemma YieX {F}(u:state 64 F)parent prev:YH parent ->YcC u parent prev ->Yje u parent(YieW parent prev).
Proof.
intros(_&Roof&_)(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&Log&Clear).
destruct Own as(l&data&n&c&Pub&Words&Floor&Head&Pos&Fit&Top&Apart).
exists l,data,n,c;repeat(split;[assumption|]).
pose proof(Log l Pub)as L.
destruct Order as(O1&O2&O3&O4&O5).
change(w2n parent+280<=2965299200)in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
destruct Words as(Data&Count&Cap).
destruct(Clear l data c Pub Data Cap ltac:(lia))as(Scratch&Heap).
intros a(Hi&Space)[(i&I& ->)|(Base&End)].
- assert(i<=16)by(cbn in I;intuition lia).
rewrite Yo in Space by lia;lia.
- destruct(N.lt_ge_cases(w2n data)scratchStart)as[H|H];[|specialize(Scratch H);lia].
destruct(Heap H(c-1)ltac:(lia))as((hp&Ptr&Bound) &_).
change(w2n Yy)with scratchStart in Bound;lia.
Qed.
Theorem YieY {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YCZ u parent prev ->Yvy u(YieW parent prev).
Proof.
intros Mu Fr Above Act Ch Low Gap(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en dst src At D S;right;right;right.
destruct(Yf7Y u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfQD u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf6C u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a(W1&W2).
destruct Order as(O1&O2&O3&O4&O5).
split;[exact W1|unfold YGh,YtY;repeat split;lia].
Qed.
Lemma YieZ parent prev a:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yz3 parent prev a ->YieW parent prev a.
Proof.
intros Fr Lo Gap A.
pose proof Fr as(Pf&Hi&_);change(w2n parent+280<=2965299200)in Hi.
unfold YieW;destruct A as[[([(i&Small& ->)|Up] &_)|(i&I& ->)]| ->].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- assert(i<=232)by(cbn in I;intuition lia);rewrite(frame_offset parent i Fr ltac:(lia));lia.
- rewrite(frame_offset parent 88 Fr ltac:(lia));lia.
Qed.
Theorem Yiea {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcC u parent prev ->Yje u parent(Yz3 parent prev) /\Yvy u(Yz3 parent prev) /\ (forall t,evaluate(Ydl,u)=(None,t) ->parent_fields u t parent).
Proof.
intros Mu Fr Above Act Ch Low Gap Pack.
pose proof(YieX u parent prev Fr Pack)as Own.
pose proof(YieY u child parent prev Mu Fr Above Act Ch Low Gap(Yfg u parent prev Pack))as Union.
pose proof(fun a=>YieZ parent prev a Fr Low Gap)as Sub.
split;[exact(YieT u parent _ _ Sub Own)|split;[exact(YieI u _ _ Sub Union)|]].
assert(Field:forall a,YieS parent a ->YieW parent prev a).
{ intros a A;pose proof(YieU parent a Fr A);unfold YieW;lia. }
destruct Pack as(tab&kk&nn&oo&cc&sz&st&_&R&_).
destruct(ready_heap u tab kk nn oo cc sz st R)as(hp&Hp&Hi).
intros t Run i I;unfold Yj.
exact(Yf6c u t parent child hp(YieS parent)Mu Fr Above Act Ch Hp Hi(fun a H=>or_intror(YieU parent a Fr H))(or_intror eq_refl)(fun a=>YieV parent a Fr) (YieT u parent _ _ Field Own)(YieI u _ _ Field Union)Run _(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.
End QcZR.
Module QcZS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPR Qto SiteTracker QE7 QeN QEQ Qr6 Qjk Qzs Ql8 QZ Qao QaG Qaq QQ Qae QN QT QJ QrP QU Qac QY.
Open Scope N_scope.
Import QTG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SourceSemantics.
Import HostMemory.
Import QiV QbxL QRk QcZR QbRS QfI Qao QaG QbAE QQ QG Qah QJ QN Qcw Qad QBW QRs QbRU Qab Qaw Qaq QY.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma Yieb {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e Yef ds ->exists sn mid,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ FLOOKUP(globals ds)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr") /\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfrk _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfrk _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec);destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[|split;[now rewrite Mrec,Mev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- repeat match goal with|H:evaluate(Assign Global _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H|H:context[match eval ?s ?e with _=>_ end] |- _=>destruct(eval s e)in H;try discriminate H|H:context[if ?b then _ else _] |- _=>destruct b in H;try discriminate H end.
injection SetRec as<-;injection SetEv as<-;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros rec parent Cur Word.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma Yiec input ctxt s0 k(fin ds:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcw.finish_body fin ->lreach(Yh guestFn_finish_child)fin Yef ds ->exists hp,Yn ds hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros D start Hit Site.
destruct(Yieb fin ds Site)as(sn&mid&Lsn&_&_&Run&Key&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct creation_rest_heap_checks as(Writers&Init&First&Entry&Main&Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _(Yfrw fin sn mid Lsn Run)))as At.
destruct(Ydad start mid YhGF YNh M(Yab _ _ _ D)Writers Init Entry Main First Obs At)as(hp&H&_&Bound&Al).
exists hp;exact(conj(eq_trans Key H)(conj Al Bound)).
Qed.
Definition Yied(fin:T)parent prev:=forall ds,lreach(Yh guestFn_finish_child)fin Yef ds ->YcC ds parent prev.
Theorem Yiee input ctxt s0 k(fin:T)child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcw.finish_body fin ->YE fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yied fin parent prev -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) /\ (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) /\ (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)).
Proof.
intros D start At Ev Cur Word Fr Gap Low Below Packs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mf.
assert(Sites:forall ds,lreach(Yh guestFn_finish_child)fin Yef ds ->forall u,Yl u=Yl ds ->Ya u(strlit "child")child ->Yje u parent(Yz3 parent prev) /\Yvy u(Yz3 parent prev) /\ (forall t,evaluate(Ydl,u)=(None,t) ->parent_fields u t parent)).
{ intros ds Site u Eq Ch.
destruct(Yfrx fin ds Site)as(_&_&_&_&_&_&_&_&Switch).
pose proof(path_mapped _ _ _ _ Mf(Yaa _ _ _ _ Site))as Md.
refine(Yiea u child parent prev _ Fr Gap _ Ch Low Below _).
- change(mapped(Yl u));now rewrite Eq.
- change(YE(Yl u)parent);rewrite Eq;exact(Switch rec parent Cur Word).
- change(YcC(Yl u)parent prev);rewrite Eq;exact(Packs ds Site). }
assert(Child:forall ds,lreach(Yh guestFn_finish_child)fin Yef ds ->Ya ds(strlit "child")child)by(intros ds R;exact(eq_trans(YU5 fin ds R)Ev)).
assert(Empty:forall ds v,lreach(Yh guestFn_finish_child)fin Yef ds ->Ya(set_var(strlit "empty")v ds)(strlit "child")child).
{ intros ds v R;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Child ds R). }
split;[|split].
- intros ds a Site _ Run.
split;[exact(proj2(proj2(Sites ds Site ds eq_refl(Child ds Site)))a Run)|].
destruct(Yiec input ctxt s0 k fin ds D At Site)as(hp&Ptr&Al&Cap).
destruct(Yf66 ds a hp(path_mapped _ _ _ _ Mf(Yaa _ _ _ _ Site))Ptr Al Cap Run)as(stop&H&_&_&Hi).
exists stop;exact(conj H Hi).
- intros ds v a Site Run.
exact(proj2(proj2(Sites ds Site(set_var(strlit "empty")v ds)eq_refl(Empty ds v Site)))a Run).
- intros x args body ls rt R Enter.
assert(Here:YN Ydl(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
destruct(Yg6x fin x _ _ R Here)as[Creation|(ds&Site&_&_&_& -> &_)].
+destruct(Yg6y fin x _ _ R Here Creation)as(sn&mid&ds&v&_&_&_&_&Site&_&_&_& -> &_).
destruct(Sites ds Site(set_var(strlit "empty")v ds)eq_refl(Empty ds v Site))as(Log&Union&_).
exact(conj Log Union).
+destruct(Sites ds Site ds eq_refl(Child ds Site))as(Log&Union&_);exact(conj Log Union).
Qed.
End QcZS.
Module QwD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QE7 QeN.
Import SiteTracker QEQ Qex Qr6 QZ Qaq QN QT QU.
Import QaG Qab QJ.
Import extra.
Import QcKG QPR Qjk Ql8 QrP QsH QN QdQ QiV Qzs Qkd Qwk QaS Qt4 QfI Qad Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yief {F}(s:state 64 F)child w:Ya s(strlit "child")child ->eval s(Cmp asm.NotEqual(YlK 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->Yj s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(YlK 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.NotEqual err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(Ym0 _ _ _ _(QU.Ybh s _ _(n2w 160)Kid)Read).
- injection Test as<-;discriminate B.
Qed.
Lemma Yieg {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->exists v,t=set_global key v s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;now exists v|discriminate].
Qed.
Lemma YatO {F}(e u:state 64 F)rec kind child:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->YE e child ->lreach(Yh guestFn_finish_child)e Ydl u ->Yj u child 160=panSem.Word(n2w 0) /\ exists sn mid v w,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ Ya sn(strlit "child")child/\evaluate(YcA,sn)=(None,mid) /\(kind<>n2w 2 ->mid=sn) /\ Yl u=Yl(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)).
Proof.
intros Cur Tag Active R.
assert(Here:YN Ydl(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
remember Ydl as q eqn:Hq in R,Here;clear Hq.
do 11 adv P R Here.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YE in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of P with lreach _ _ _ ?s0=>set(sn:=s0)in*end.
assert(K:Ya sn(strlit "kind")kind/\Ya sn(strlit "child")child)by(unfold sn,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct K as(K&Ch).
assert(Psn:lreach(Yh guestFn_finish_child)e YcA sn)by exact(lrs _ _ _ _ _ _ P(l_seql _ _ _)).
keepseq P R Here Create.
lazymatch type of Create with evaluate(_,_)=(None,?m)=>rename m into mid end.
keepseq P R Here SetEv. keepseq P R Here SetRec.
pose proof(Ymr(strlit "child")YcA eq_refl _ _ None Create Logic.I)as Km.
destruct(Yieg _ _ _ _ SetEv)as(ve& ->);destruct(Yieg _ _ _ _ SetRec)as(vr& ->).
lazymatch type of P with lreach _ _ _ ?s0=>set(ds:=s0)in*end.
assert(Kds:Ya ds(strlit "child")child)by(unfold Ya;change(FLOOKUP(locals mid)(strlit "child")=Some(ValWord child));rewrite Km;exact Ch).
assert(Main:Yj u child 160=panSem.Word(n2w 0) /\Yl u=Yl ds).
2:{ destruct Main as(Flag&Eq);split;[exact Flag|exists sn,mid,ve,vr].
split;[exact Psn|split;[reflexivity|split;[exact Ch|split;[exact Create|split;[|exact Eq]]]]].
intros Ne;refine(YdCx sn mid _ Create).
unfold Ya in K|-*;rewrite K;intros X;apply Ne;now injection X. }
clearbody ds;clear -P R Here Kds.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&_&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0))).
- adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YFo _ _ _ _ _ _ Rc)as(_& ->);split;[|reflexivity].
refine(Yief _ child k _ Test2 Br2).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kds.
- destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&_&_&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pc.
destruct(tif _ _ _ _ _ _ _ _ Pc Rl2)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YFo _ _ _ _ _ _ Rc)as(_& ->);split;[|reflexivity].
exact(Yief _ child k Kds Test2 Br2).
Qed.
Lemma Yieh {F}(mid u:state 64 F)v w low:Yl u=Yl(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)) ->YaK low(globals mid) ->YaK low(globals u).
Proof.
intros Eq A;pose proof(f_equal(@globals 64 F)Eq)as G;change(globals u=(globals mid|+ (strlit "ev",v)) |+ (strlit "cur_cont",w))in G.
rewrite G;apply Ytj;[reflexivity|];apply Ytj;[reflexivity|exact A].
Qed.
  Theorem Yiei {F}(x mid ep en u:state 64 F)child rec kind parent prev:code mid=Yi ->Yl mid=Yl x ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl en=Yl ep -> (forall a,w2n Yy<=w2n a ->memory en a=memory x a) -> (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals x)key) ->YE x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 16=panSem.Word kind ->w2n Yy<=w2n rec ->w2n rec+16<dimword 64 ->w2n Yy<=w2n child ->w2n child+160<dimword 64 ->lreach(Yh guestFn_finish_child)en Ydl u -> (kind=n2w 2 ->Yl en=Yl x ->Yj x child 160=panSem.Word(n2w 0) ->forall sn m,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,m) ->Yj m child 160=panSem.Word(n2w 0) ->memaddrs m=memaddrs x/\(forall low,YaK low(globals x) ->YaK low(globals m)) /\ forall a,Yep x parent a ->memory m a=memory x a) -> (kind=n2w 2 ->forall sn m,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,m) ->Yj sn child 160<>panSem.Word(n2w 0) ->Yj m child 160<>panSem.Word(n2w 0)) ->YcC x parent prev ->YcC u parent prev.
Proof.
intros C Mid Epi En Hi Keys Act Cur Tag Rl Rh Cl Chh R Create Failed Pk.
assert(CurE:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(ActE:YE en child)by(unfold YE;rewrite Keys by(cbn;tauto);exact Act).
assert(TagE:Yj en rec 16=panSem.Word kind)by(unfold Yj;rewrite Hi by(rewrite Yo by lia;lia);exact Tag).
destruct(YatO en u rec kind child CurE TagE ActE R)as(Flag&sn&m&v&w&Psn&Fsn&Kid&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 F)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memaddrs 64 F)Eq)as Du;change(memaddrs u=memaddrs m)in Du.
assert(FlagM:Yj m child 160=panSem.Word(n2w 0))by(unfold Yj in Flag|-*;now rewrite<-Mu).
  assert(FlagX:Yj x child 160=panSem.Word(n2w 0)).
{ assert(FlagS:Yj sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kind=n2w 2))as[Two|Other];[|now rewrite<-(Skip Other)].
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso;exact(Failed Two sn m Psn Fsn Pre NZ FlagM)]. }
unfold Yj in FlagS|-*;rewrite(f_equal(@memory 64 F)Fsn:memory sn=memory en),Hi in FlagS by(rewrite Yo by lia;lia);exact FlagS. }
assert(Same:Yl en=Yl x).
{ rewrite En,<-Mid;apply(Yhzz mid ep child C);[| |exact Epi].
- unfold YE;rewrite(f_equal(@globals 64 F)Mid:globals mid=globals x);exact Act.
- unfold Yj;rewrite(f_equal(@memory 64 F)Mid:memory mid=memory x);exact FlagX. }
assert(Fx:Yl sn=Yl x)by(now rewrite Fsn).
assert(M:memaddrs m=memaddrs x/\(forall low,YaK low(globals x) ->YaK low(globals m)) /\ forall a,Yep x parent a ->memory m a=memory x a).
{ destruct(classic(kind=n2w 2))as[Two|Other];[exact(Create Two Same FlagX sn m Psn Fsn Pre FlagM)|].
rewrite(Skip Other);split;[exact(f_equal(@memaddrs 64 F)Fx)|split].
- intros low;now rewrite(f_equal(@globals 64 F)Fx:globals sn=globals x).
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fx). }
destruct M as(D&G&W).
refine(Yoi x u parent prev Pk(eq_trans Du D)_ _).
- intros low A;exact(Yieh m u v w low Eq(G low A)).
- intros a A;rewrite Mu;exact(W a A).
Qed.
End QwD.
Module QwA.
Import Q5T QjP QgW Qup Qum Qan QcQx QcQY Qhr Qay QaC QcQJ QJx QcQB Qa3 Qt4.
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
Import Qve QbsI QcM Qat QZ QdQ Qdw Qgi Qfb FrameIterationWork Qa5 Qao QfI QbR QaG QaU Qm4 QaX QaR QQ QbF Qac QCZ QJ Qab QlL QcQs QcQz QN Qa3 Qru Qcu.
Import QiV Qjk Qeg QE7 QEQ SiteTracker QTG Qr6 QU QcQb Qwk QaS Qcw Qso QT Qc1 QGI QH4.
Import Ast.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma Yiej {F}(e sn:state 64 F)rec kind message:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->Yj e rec 40=panSem.Word message ->lreach(Yh guestFn_finish_child)e YcA sn ->Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")message.
Proof.
intros Cur Tag Field R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcA<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfrv _ _ _ NW Rl)as ->.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?s0 _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv s0 rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
lazymatch type of Ev3 with eval ?s0 _=Some ?a=>assert(T3:a=ValWord message)by(apply(YFv s0 rec 40 message a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v2 v3;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yfrt _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  Theorem Yiek(start x mid ep en z sn m:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor result:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbC x log ->mapped x ->YbX start x ->Yvh start x ->YsS x bs tx msg fence first ->Ys2 x msg ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YD bs)+59<=w2n tx ->Yaw x ->YbV bs tx log bo arr floor ->You bs tx msg fence first x -> (forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YSZ x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first) ->YiIV start(clock z) ->YiIR start ->YaI x child rec((parent,prev)::rest) ->Yl mid=Yl x ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl en=Yl ep ->Yj x child 160=panSem.Word(n2w 0) ->Yl en=Yl x ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(result,z) ->Yah result ->Yj x rec 16=panSem.Word(n2w 2) ->lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,m) ->Yj m rec 8=panSem.Word prev ->memaddrs m=memaddrs x/\(forall low,YaK low(globals x) ->YaK low(globals m)) /\ forall a,Yep x parent a ->memory m a=memory x a.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Keys Ready Get Clear Chain Mid Call End Clean Same HitEn BodyRun Finish Tag Psn Fsn Pre Slot.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(proj1(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaM _ _ _ N))))as BaseChild.
assert(Fr:YH parent)by exact(proj2(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl))).
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc0 Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaM _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ _ _ _ Ms HitEn).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymt _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiJC start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count Dirty _ _ _=>False_ind _(Dirty Clean)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YE in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Tail:Yzu x((parent,prev)::rest)).
{ destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(Resources:Y8h en parent prev rest bs tx msg fence first).
{ refine(YiI9 x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ Tail High Transfer).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
pose proof(proj1(Yh6L start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(YaM _ _ _ N)))as Fc.
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
assert(MemEn:forall p i,Yj en p i=Yj x p i).
{ intros p i;unfold Yj;now rewrite(f_equal(@memory 64 _)Same:memory en=memory x). }
assert(EntryKey:Yi0A bs tx msg fence first en child rec).
{ intros Tag0 pm Field;rewrite MemEn in Tag0,Field.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag0 pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[rewrite MemEn;exact Cell|exact(conj AboveKey(Ycf x en bs tx msg fence first key Move Held))]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YSZ en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi1W x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ Tail Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- rewrite(f_equal globals Same:globals en=globals x)in Name;exact(Ready count Name Pos). }
assert(Paths:YiJK en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link0 sn0 m0 Path0 Eq0 K Kid Msg Pre0 Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
assert(Link:exists kind message,Yjd en rec parent prev kind message).
{ inversion Ch as[|? ? a b k0 m0 fs0 Kind0 Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k0,m0.
unfold Yjd in Saved|-*;rewrite !MemEn,(f_equal(@memory 64 _)Same:memory en=memory x);exact Saved. }
destruct Link as(kind&message&Link).
assert(Two:kind=n2w 2).
{ destruct Link as(_&_&K&_);rewrite MemEn,Tag in K;now injection K. }
subst kind.
assert(Kid:Ya sn(strlit "child")child).
{ unfold Ya;rewrite(prefix_child en sn Psn),(f_equal globals Same:globals en=globals x);exact A. }
destruct(Yiej en sn rec(n2w 2)message ltac:(rewrite(f_equal globals Same:globals en=globals x);exact B) (proj1(proj2(proj2 Link))) (proj2(proj2(proj2 Link)))Psn)as(Kd&Msg).
assert(Shape:exists o,result=Some o/\((exists rv,o=panSem.Return rv) \/exists exn,o=Exception(strlit "EvmErr")exn)).
{ destruct result as[o|];[|contradiction Finish];exists o;split;[reflexivity|].
destruct o;cbn in Finish;try contradiction;[left;eexists;reflexivity|subst;right;eexists;reflexivity]. }
destruct Shape as(o& -> &Flow).
destruct(YiJL start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn Get Clear Addr ltac:(unfold YbC in Jx|-*;rewrite(f_equal globals Same:globals en=globals x);exact Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths o message empty Flow BodyRun Ce WordEn Link sn m Psn Fsn Kd Kid Msg Pre Slot)as(_& (Deposit&Pass&Park) &_).
destruct(YiIh en sn m Me Fsn Pre)as(Dom&Grow).
split;[exact(eq_trans Dom(f_equal(@memaddrs 64 _)Same))|split].
{ intros low;rewrite<-(f_equal globals Same:globals en=globals x);exact(Grow low). }
destruct(YiId en m child parent prev rest bs tx msg fence first(YiIe x en root stack child rec parent prev rest bs tx msg fence first N Tail High Transfer)Deposit Dom Grow Pass Park)as((_& (_&_&Cells&_) &_) &_).
intros a Cell;rewrite<-(f_equal(@memory 64 _)Same:memory en=memory x);apply Cells.
unfold Yep,YyM,YSc,Yj in Cell|-*.
rewrite(f_equal(@memory 64 _)Same:memory en=memory x);exact Cell.
Qed.
End QwA.
Module QcZT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPR SiteTracker QE7 QeN Qr6 Qjk Qzs Qao QaG QQ QN QT QJ QU.
Open Scope N_scope.
Import QTG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SourceSemantics.
Import HostMemory.
Import QiV QfI Qao QaG QQ QJ QN Qcw QRs Qab.
Import ListNotations.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QcZS Q7d QcQY QcQb Qkd QbO Qba QwA.
Lemma Yiel(en z:T)r child rec parent prev cut:mapped en ->YE en child ->YH child ->YH parent ->w2n rec<=w2n child ->w2n child+280<=w2n prev ->evaluate(Qcw.finish_body,en)=(r,z) ->cut<=clock z ->YcC en parent prev -> (forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->evaluate(YcA,sn)=(None,mid) ->cut<=clock mid ->exists bs tx msg fence first,YiXf en mid child rec parent prev[]bs tx msg fence first) ->Yied en parent prev.
Proof.
intros M A Fc Fp Bound Gap Run Low Full Effect ds Site.
destruct(Yieb en ds Site)as(sn&mid&Path&Eq&Ch&Body&Key&Mem&_).
assert(After:YcC mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdCx sn mid Other Body);change(YcC(Yl sn)parent prev);now rewrite Eq. }
pose proof(Ya7 _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Run Body)as Time.
destruct(Effect sn mid Path Eq Kind(eq_trans Ch A)Body ltac:(lia))as(bs&tx&msg&fence&first&Keep&Keys&Regions&Park).
destruct(YiIh en sn mid M Eq Body)as(D&Mono).
assert(Packets:forall p q,List.In(p,q)[(parent,prev)] ->YH p/\w2n child+280<=w2n q/\YcC en p q).
{ intros p q[Hit|[]];injection Hit as<- <-;auto. }
destruct(YiId en mid child parent prev[]bs tx msg fence first Packets(YiIc en mid child rec Fc Bound Keep Keys)D Mono Regions Park)as((_& (_&_&K&_) &_) &_).
exact(Yoi en mid parent prev Full D Mono K). }
refine(Yoi mid ds parent prev After _ _ _).
- rewrite(YbJ _ _ _ _(Yaa _ _ _ _ Site)).
exact(eq_sym(proj1(YiIh en sn mid M Eq Body))).
- intros low(hp&H&B);exists hp;exact(conj(eq_trans Key H)B).
- intros;now rewrite Mem.
Qed.
End QcZT.
Module QcZU.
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
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaG QJ QT Qao Qaa QQ SiteTracker.
Import QY QaU QZ Qac Qab QG Qad Qbv Qr6 QaI.
Import FrameIterationWork Qa5 Qb8 QaR.
Import Qcw Qkc Qah QaX Qj5 Qa3 QJ7 QiV QRs Qbr Qgc QbF QgZ Qh7 QhA Qcs QzM QdP QcM Qjy Qjx.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qwx QaP Qaa Qa5 QaR Qcw QY QcZS Qeu QbR.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Yiem(x:T):=forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) /\w2n(Y8(memory x)rec 48)<=w2n prev.
Definition Yien(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->YbX start x ->Yiem x/\ (forall child rec parent prev rest,YaI x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->Yied en parent prev).
Theorem Yieo input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->Yien start(cut+1) ->YwB start cut.
Proof.
intros D start Layout Heads head x y j H Pre On Run Ony Step Low Bx.
set(lower:=cut+1)in*.
pose proof Bx as Bank.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ymw y)by(destruct(Ye8 y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcw.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y0x input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YE in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZZ start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yo by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg6i x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&_).
destruct(Heads head x H Pre On Late Bank)as(Chain&Merge).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj Ev(conj Cr Ch)).
destruct(Chain child rec parent prev rest C)as(Out&Mark).
split;[|split].
- intros p r R A;rewrite Cr in R;injection R as<-;rewrite Mr in A;now injection A as<-.
- intros r p R A;rewrite Cr in R;injection R as<-;rewrite R8 in A;now injection A as<-.
- intros c0 r0 p0 b0 A B E F mid0 ep0 en0 r z I0 F0 S0 Ep0 Route0 Edge0 Ven0 Before0 Run0 Flow0 L0.
rewrite Ev in A;injection A as<-;rewrite Cr in B;injection B as<-.
rewrite Mr in E;injection E as<-;rewrite R8 in F;injection F as<-.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
refine(Yiee input ctxt s0 k en0 child rec parent prev D Ven0 _ _ _ Fp ltac:(lia)Sc Gp(Merge child rec parent prev rest C ep0 en0 r z Route0 Edge0 Run0 Flow0 L0)).
+unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
+rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr.
+unfold Yj;rewrite Hi0;[exact G0|].
rewrite Yo by(pose proof(w2n_lt rec);lia);change(w2n Yy)with scratchStart;lia.
Qed.
End QcZU.
Module QcZV.
Import QfR Qao.
Import QcZK QcZL QcWs QcWq QcSW Qgw Qgz QcKI QjP QlO Qa5 QaR QhE Qge SiteTracker QU QaP Qat.
Import Qbr QiH QXe Qt4 QcWv Qbgj QdQ.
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
Import Qdw Qcw QaG Qcs QQ QaI Qac Qb9 QJ Qab QcWz Q7t Qjg QcF QN Qay Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZT QcZU QcZS QbR Qa3 QcSW.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem Yiep start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)) ->forall x a ep en z result child rec parent prev rest,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->live_history L head x ->L x ->Yl a=Yl x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Yiem x ->YaI x child rec((parent,prev)::rest) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->reached driver head Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(result,z) ->lower<=clock z ->Yied en parent prev.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(Ycb x a Same(proj2(proj1 Lx))) (YgL _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)as(EpLinks&Protected&_).
pose proof(Ycb ep en Entry EpLinks)as Links.
pose proof(Yps x a en(Ynk x a Same) (Yps a ep en Protected(Ynk ep en Entry)))as High.
destruct(Y0n start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(Ymq x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YiXa start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
refine(Yiel en z result kid slot parent prev lower Me Act Fc Fr ltac:(lia)Ahead Run Time _ _).
{ destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&_&Full&_).
unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-;exact Full. }
intros sn mid Path Eq Kind Ch0 Pre Cut.
destruct(Yidr en sn slot kid parent prev kind pm Path Cur Act Link)as(Ch&Tag&Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
pose proof(Yi09 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi0B bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:YiXj en bs tx msg fence first kid slot parent prev pm lower).
{ refine(YiXy start x en bs pl rows n bo arr tx log buf msg fence first floor kid slot parent prev pm rest lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(Yidp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter x a ep en z result kid slot parent prev pm rest Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Yaa _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words&Kept&Move&Parked) &Reads&_).
exists bs,tx,msg,fence,first;exact(conj Words(conj Kept(conj Move Parked))).
Qed.
End Driver.
End QcZV.
Module QcZW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao QbU FrameIterationWork QaB.
Import Parameters.
Import QbG Qbr QaX Qcw Qgc QdQ QcX QbU Qge.
Theorem Yieq {F}(iter site:state 64 F):code iter=Yi ->follows_route YwW YR iter YmS site ->exists mid ep,evaluate(Ye2,YaX iter)=(None,mid) /\Yl mid=Yl iter/\evaluate(QdQ.epilogue_call,mid)=(None,ep) /\eval ep YlE=Some(ValWord(n2w 0)) /\Yl site=Yl ep.
Proof.
intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
assert(S1:s1=YaX iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(YaD YF Ye2(YaX iter))as(j&W).
destruct(YahR _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|split;[|inversion E7;reflexivity]]]].
inversion E6;subst.
match goal with G:eval _ _=Some(ValWord ?w),B:(if _ then _ else _)=_|- _=>destruct(negb(bool_decide(w=n2w 0)))eqn:Br in B;[discriminate B|];apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;exact G end.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX iter)pc)u n Code Call N);unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcU,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QcZW.
Module QcZX.
Import QaW Qbtb QnL.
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
Import Qbdn QbdZ Q4j QMf Qbg6 QdU Qbdm QbdV Qbdk QZ QT QcP Qa2 QbZ Qjd Qcq Qc1 Qaa QbL Qao Qjt Qbj QaG QaP QuB QQ QbF Qjq QgE Qx2 QpT Qac QJ Qab Qaj Qjm Qk6 QN Qa3 Qxp Qld Qae Qbs Qas Qbg8 QxH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QkA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QlT QT QcP Qav QiY Qke Qmw QQ QdX QJ QN QoB QG.
Open Scope N_scope.
Import Qai Qas Qcp QaG QbK QbL Qao Qaa Qab Qlu Qb9 QaI QY QZ QRV Qng QPW Qcq.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YD9 neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq2(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yier input ctxt s0 k lower head last child rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)head ->mapped head ->Ya6 head child rec ->YH child ->w2n rec+104<=w2n child ->scratchStart<=w2n rec ->Yj head child 112=panSem.Word msg ->Yzn head child rec msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya6 last child rec.
Proof.
intros D start Init Root M(Ev&Cur&Em&Placed)Fr Gap Lo Ptr Mode U P Time Run.
destruct(Yh94 input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A&C&_&Keep).
refine(conj A(conj C(conj(YtF _ head last _ _ Em Run)_))).
apply(Yf95 head last child Placed).
+intros a Field.
destruct(YetK child rec a Fr Gap Field)as(Away&High).
refine(Keep a ltac:(lia) (or_intror High)_ Away).
destruct Field as(i&Off&Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(CapInit:Yek(w2n child)(globals head))by(exists fp,top;auto).
destruct(Y0O _ head last _ _(proj1 M)Ex Live CapSafe CapInit Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YZu=Some(ValWord f))in Fptr.
rewrite(Yb69(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YZu in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yies input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Ybm s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Ybm,s))) ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ypu s ev rec ->YgbW false s t ev rec ->YA8 s ->Ycp t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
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
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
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
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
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
destruct(YbV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya6 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(Yf95 opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YiC final t child cr Final(Yier input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End QcZX.
Module QcZY.
Import QU QnL.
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
Import QdU QT Qjd Qcq Qaa QbL Qao Qjt QaG QaP QQ QbF QpT QJ Qab Qjm Qk6 QN Qa3 Qxp Qbs Qas QxH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QkA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QlT QT Qav QiY Qke Qmw QQ QdX QJ QN QoB.
Open Scope N_scope.
Import Qas Qcp QaG QbL Qao Qaa Qab QaI QRV Qng QPW Qcq.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YD9 neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq2(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qcq QRV QpT Qnb Qcp QcZX.
Lemma Yiet {F}(op opened entry:state 64 F)ev rec m child cr:mapped op ->Y7 op ->empty_word op ->YE op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya op(strlit "msg")m ->Ya op(strlit "kind")(n2w 2) ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YJ4 cr a ->memory entry a=memory opened a) ->YH child ->empty_word entry ->Ya6 entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp&fp&top& (_&Fe&Se) &_&_&_&Low&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as<-.
pose proof(YHr op opened ev m fp m _ _ M Ev Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybs op m 120)Run)as CodeRoom.
pose proof(YHW op opened _ M Arena Run Logic.I)as Post.
destruct(YVx op opened ev(n2w 2)m fp m _ _ M Em Ev(ex_intro _ rec Prev)Kind Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybs op m 120)CodeRoom Run Post)as(cc&cr0& [= <-] &_&Cur0&Bottom&Gap&Placed&_).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as<-.
refine(conj Act(conj Cur(conj Empty _))).
apply(Yf95 opened entry child Placed).
- intros a Field;apply Other.
destruct(YetK child cr0 a Fr Gap Field)as(_&Bound).
intros(i&L&Eq);subst a.
pose proof(w2n_lt child);rewrite Yo in Bound by lia;lia.
- destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite G;exists f,top;auto.
Qed.
End QcZY.
Module ReceiptHistoryRelocationStep.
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
Import QDT QvH QxQ Qab Qaj QaQ Qar Qbs QbYB QaE Qay.
Open Scope N_scope.
  Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=forall owns,YZ x bs tx msg fence first owns ->YZ y bs tx msg fence first owns/\ forall b len,owns b len ->(w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b) ->forall p,YA b len p ->memory y p=memory x p.
Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YSW x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yl y=Yl x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.
Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YN3 s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.
Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YG3 s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.
Module QcZZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QhH Qbf QbYB QbYD Qr2 QZ QT QbMM QbMP Qb0c QU Qav Qd8 QajC QQ Qa9 QdX QfH Qac QdH QE4 Qaf Qaq QacZ QJ QbMN Qeq Qaj Qcv QaL QUZ QN Qar Qau Qay Qbx QaT QxZ Qae Qa7 QdS Qak QkR Qa0 QEJ QcI Qb3 QjQ QbI1 QYh Qha.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)) /\ YeV(strlit "htab_set")=true/\YeV(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx: (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->Ygg s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YG3 en s t tx msg Cov(YN3 s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YN3 en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb1 s bs tx/\Yb6 s tx/\ (forall spec,List.In spec tx_rows ->Ygq s tx spec) /\ (forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YA msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(Yzr s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yh7 s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCm s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdaT clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdA _(@Yb2 F 10)p Good s t r(YJ _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb2 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcN s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YVj en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YD bs)).
{ exact(YfsN en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yq row) ->Ybj z hp row ->YaR z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yj z tx 24=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->YaR z hp row/\ YK8(Yq row)(array_order(table_arrays_at row)) (Yc9(table_arrays_at row))key hp(Yav row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdaH z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YG3 en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf3L z t bs pl rows n bo arr tx log builder msg fence first O transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdZ t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(YgP7 z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu4 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YVj en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(Ynz en z clear_storage Yu4(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfsF z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjL z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YG3 en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM z bs tx msg fence first base X Tables RX)as Group.
pose proof(YfeA z t bs tx msg fence first O Group(or_introl Buffer) (proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(YdZ t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I(_&Bound)p0 W;apply Words;right;pose proof(proj2 Order);unfold YA in W;lia. }
apply(Y7d z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgPB z t bs pl rows n bo arr tx log builder msg fence first hp(YD bs)64 Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QcZZ.
Module Q2r.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC Qb3 QZ QT QHZ QU QvH QaE Qiq QQ Qha QQJ QYh Qac QbC QJ Qeq Qcv QjQ Qb3O QkQ Q1c QaL QN8 QUZ Qar Qau QaT Qae QdS QkR Qa0 QcI Qad.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YP).
{ left;unfold base;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
split.
- apply(YdZ t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YW8 s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I(L&_)p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Yde s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YA in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzb en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEt jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb1 z bs tx).
{ apply(YfsS s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yav row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yq row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf3L z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdZ last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf3K false z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdZ last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Q2r.
