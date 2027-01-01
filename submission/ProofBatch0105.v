From Candidate Require Import ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0044 ProofBatch0055 ProofBatch0068 ProofBatch0067 ProofBatch0069 ProofBatch0070 ProofBatch0077 ProofBatch0074 ProofBatch0057 ProofBatch0079 ProofBatch0045 ProofBatch0071 ProofBatch0088 ProofBatch0104 ProofBatch0063 ProofBatch0093 ProofBatch0072 ProofBatch0076 ProofBatch0056 ProofBatch0078 ProofBatch0080 ProofBatch0041 ProofBatch0103 ProofBatch0004 ProofBatch0060 ProofBatch0065 ProofBatch0059 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0019 ProofBatch0010 ProofBatch0058 ProofBatch0061 ProofBatch0086 ProofBatch0083 ProofBatch0064 ProofBatch0084 ProofBatch0026 ProofBatch0009 ProofBatch0073 ProofBatch0075 ProofBatch0005 ProofBatch0008 ProofBatch0030 ProofBatch0062 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0091 ProofBatch0092 ProofBatch0095 ProofBatch0097 ProofBatch0081 ProofBatch0101 ProofBatch0102 ProofBatch0096 ProofBatch0100 ProofBatch0087 ProofBatch0082 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qbpo.
Import Qas Qai.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah Qbm QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan QbY Qab Qbi Qat QfS Qa9 Qau.
Import alignment.
Import QbO QbE Qdq QhW Qh9 Qc1 Qc7.
Import alignment.
Import QcC QfO QaD QaJ Qas Qb3 QcF QaT QbE.
Import Qb6m QuJ Qpl Qbh.
  Theorem Yh2Q input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ye3 en bs arr ->Ye3 last bs arr.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time R0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
pose proof(proj2 Inv)as(h2&parts&records&zones&old&fresh&index&H2&_&OldRows&_&_&Strong&_).
assert(Eh:h2=hp)by(unfold Yn in H2,Hp;rewrite Hp in H2;injection H2 as ->;reflexivity).
subst h2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YV m c kl ->w2n bs+80<=w2n c/\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V&Wd&Wide&Live) &Apart).
destruct(YcE en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
assert(BlockT:List.Forall2(YaU last bs)(block_rows++[YaL])os).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|]|exact Br].
- intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Ir)|reflexivity].
- intros x Cx;apply Old;unfold YD in Cx;unfold lo in*;lia. }
intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(Yeww last last bs _ items os(fun _ _=>eq_refl)BindT BlockT q Inq)as(m&Im&Am).
assert(ImAll:List.In m((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Im).
assert(Rm:Ybl last hp m).
{ destruct(proj1 Gr m ImAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Ymt en last hp hp(Yo m)(Yaw m)(table_stride m)(table_lanes m)(table_arrays_at m)ContentQ(N.le_refl _)WidthQ eq_refl Dom Byte).
intros b0 n0 cellQ SegQ CellQ;destruct(SegLo m ImAll b0 n0 SegQ)as(SLo&SHi).
unfold YD in CellQ;apply Old;unfold lo in*;lia. }
assert(Eqm:q=m).
{ apply(Yba last hp' hp q m(YaQ last hp' q(ReadyT q Inq))Rm);exact(eq_sym Am). }
subst q.
destruct(Yeww en en bs _ os old(fun _ _=>eq_refl)Br OldRows m Im)as(i&Ii&Ai).
assert(Emi:m=i).
{ apply(Yba en hp hp m i(proj1(proj1 Gr m ImAll))(YaQ en hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp old OldRows(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c kl Seg).
Qed.
End Qbpo.
Module Qbpp.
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
Import QDG Qat Qa9 Qau QbO Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qb8B Qb88 Q5t Qkt Qb8D.
Import QaU Qai.
Import QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG.
Import SourceSemantics.
Import Qah Qfq Qbm QeZ QG Qde Qdn Qac QhI Qan QbY Qb9 Qab Qat QfS Qfi Qa0 Qa9 Qau QeO Qdq QhW Qh9 Qc1 Qc7 Qkv QfO Qas Qb3 QaT QU QZ Qcq QbLY Qbpl Qbpn Qbpo QuJ Qaz QcM QhJ QaD QbO.
  Theorem Yh2R input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall x:word 64,lo<=w2n x ->w2n x+8<=w2n bo ->memory last x=memory en x.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time x Lo Hx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(OwnBo:owns bo 72)by(left;left;left;unfold YbE,journal_output_regions,YLt;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.
  Theorem Yh2S input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ye3 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->Ye3 t bs arr/\forall x:word 64,YD(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut R0 K88 KBo BoArr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YqR s t bs _ Eq R0)|intros x _ _;exact(f_equal(fun z=>memory z x)Eq)].
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
pose proof(YqR s en bs _ Entry R0)as Ren.
assert(KeyArr:w2n(YE bs)<=w2n arr+128)by lia.
destruct(Yh2P en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Ren KeyArr Exec)as(Tf&_&RowsF).
pose proof(Yewr en bs bo arr ltac:(lia)BoArr Ren)as Env.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YqR fin before bs _ Next RowsF)as Rb.
pose proof(Yh2Q input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)Rb)as RowsL.
split;[exact(YqR last t bs _ Exit RowsL)|].
intros x XGap Lo.
assert(XBo:w2n x+8<=w2n bo)by(unfold YD in XGap;lia).
change(memory(Yj t)x=memory s x);rewrite Exit;change(memory last x=memory s x).
rewrite(Yh2R input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)x Lo XBo).
change(memory(Yj before)x=memory s x);rewrite Next;change(memory fin x=memory s x).
rewrite(Yh2M en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv x Me Te In Exec Env K88 KBo XGap).
change(memory(Yj en)x=memory s x);now rewrite Entry.
Qed.
End Qbpp.
Module Qbpq.
Import Qas Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qag QbY Qab Qbi Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qdq.
Import alignment.
Import QcC Qnr Qkv QfO QaD QaJ Qas Qb3 Qw6 Qbh QbE Qaup QzS QG Qaa Qab Qac Qht Qag.
Local Abbreviation allocation:=(YhT false).
Import QatX QdO Qld Qw6 Qkv Qaup Qb7z Q78 Qmu QeB Qpl QEf QeX.
Import Qb80 QcC QuJ.
  Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU t bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB s hp r) ->(forall r,List.In r old ->YaB t top r) ->Ye3 s bs arr ->Ye3 t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(Yv9 t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.
  Theorem Yh2T {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbA s msg ->Ye3 s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye3 t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yeys initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=YeW s hp dir parts records zones).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k S).
- exact(Yon s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YDN s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=YxX parts hp top).
assert(Shape:more=parts \/(more=YqW parts hp top/\w2n hp+24<=w2n top))by(unfold more,YxX;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,YcP parts records zones b k ->YcP more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcW t top dir more records zones).
{ refine(YqC s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yao _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YDN s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YD in Cell;lia. }
assert(OwnBuf:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YD b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YD in Cell;[right|left];lia. }
assert(Fb:forall a,YD bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YD in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YD tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YD in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybl s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YC0 t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(YeZQ s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(Yd7 index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YlZ s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Ft;unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(Y2R s t hp top dir parts records zones index(Yd7 index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qbpq.
Module Qbpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm QbpR Q0I Qas QeX QZ QT QU Qb3 Qc2 QKz QQ QbO Qlq Qau QaT Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yh2U {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yd2 t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Slab) &Last)Bin D Q Tk K V Run.
destruct(Yh1W s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun p k=>p=fence0/\k=len0)(fun _=>True)Cover M ltac:(split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[split;[exact Heat|split;[intros p k(-> & ->);exact Slab|intros;exact I]]|exact Last])Bin D Q Tk K V Run)as((Final&h&ps&rs&zs&os&fs&ix&P&Cat&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&_) &End) &Keep).
- split;[split;[exact Final|exists h,ps,rs,zs,os,fs,ix]|exact Keep].
do 17(split;[assumption|]).
exact(conj(conj Heat0(Shield fence0 len0(conj eq_refl eq_refl)))End).
Qed.
Theorem Yh2V {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret(fence0:word 64)(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yd2 t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0).
Proof.
intros owns M Init Bin Tin Sz D S Row Tk K V Run.
refine(proj1(Yh2U s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns fence0 len0(fun _ _ H=>H)M Init Bin D _ Tk K V Run)).
right;exists tr,src;auto.
Qed.
End Qbpr.
Module Qbps.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W.
Import QlC Q0I Qek.
  Theorem Yh2W {F}(b s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b0:word 64)(n0:N)=>owns b0 n0 \/sources b0 n0 in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->Y7 s bs tx msg fence first ext ->Ycf(sources)b s ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first ext/\Ycf(sources)b t.
Proof.
intros owns ext M Init Ext Kb Bin D Q Tk K V Run.
assert(Q2:YenE s tx br ext key).
{ destruct Q as[(Fit&Cov)|R];[left;split;[exact Fit|intros a W;destruct(Cov a W)as(b0&n0&O&C);exists b0,n0;exact(conj(or_introl O)C)]|right;exact R]. }
destruct(Yepq true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret ext(fun b0 n0 H=>or_introl H)M(conj Ext(proj2 Init))Bin D Q2 Tk K V Run)as((Rt&_) &Keep).
split;[exact Rt|].
intros b0 n0 a S C;rewrite(Keep b0 n0 a(or_intror S)C);exact(Kb b0 n0 a S C).
Qed.
End Qbps.
Module Qbpt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qas Qby Qab QJ.
Open Scope N_scope.
Import Qbh Ql7 QaJ Qat Qw6 Qlq QeX.
  Lemma Yh2X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fence0:word 64)(len0:N):Yj t=Yj s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,Ydn s h reg rs ->Ydn t h reg rs).
{ intros h reg rs G;eapply YlZ;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YC0 _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YC0 _ _ _ _ _ _=>split;[exact Packet|eapply YeZR;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuX s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
End Qbpt.
Module Qbpu.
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
Import QDG Qat Qa9 Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD Qb3 QJq QlO QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W Qrz QKz Qab QaT QU.
Import Qb88 Qbpm Qaz QaD.
  Import Qbpn Qbpr Qbps Qbpt QLj Qlq QeX QlC Q0I.
  Theorem Yh2Y {F}(s t b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(k:N)=>owns b1 k \/sources b1 k in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->Y7 s bs tx msg fence first ext ->Ycf(sources)b0 s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ Y7 t bs tx msg fence first ext/\Ycf(sources)b0 t.
Proof.
intros owns ext M SlabS ExtS Kb Addr Aw Indexed Run.
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabS)as Inv.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yh2X s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry SlabS)as SlabEn.
pose proof(YdV en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(Ywg s en bs tx msg fence first ext Entry ExtS)as ExtEn.
assert(KbEn:Ycf(sources)b0 en).
{ intros b1 k a Sg C;change(memory(Yj en)a=memory b0 a);rewrite Entry;exact(Kb b1 k a Sg C). }
pose proof(Yh2V en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv fence0 len0 Me SlabEn Member InSpec eq_refl D S I T K V Body)as SlabFin.
destruct(Yh2W b0 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL _ addr(n2w 1)rv sources Me Ie ExtEn KbEn Member D ltac:(right;exists spec,aw;split;[exact InSpec|split;[reflexivity|split;[exact S|exact I]]])T K V Body)as(ExtFin&KbFin).
split;[exact(Yh2X fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit SlabFin)|split].
- exact(Ywg fin t bs tx msg fence first ext Exit ExtFin).
- intros b1 k a Sg C;change(memory(Yj t)a=memory b0 a);rewrite Exit;exact(KbFin b1 k a Sg C).
Qed.
End Qbpu.
Module Qbpv.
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
Import Qat QbV Qa0 QeX Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf Qw6 QWs Qpl QcG Qk3.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:= (Y7 s bs tx msg fence first owns/\ YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>if warm then YcP parts records zones packet bytes/\YC0 s h parts records zones msg else YcP parts records zones packet bytes)).
Import Qb43 Qlq QeX.
  Theorem Yh2Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop)(fence0:word 64)(len0:N):owns(n2w 88)(w2n bs+80-88) ->mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0).
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcE s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcW t top dir parts records zones).
{ eapply(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(Yon s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Ydw s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(Yh1 s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(YcP parts records zones packet bytes/\YC0 t top parts records zones msg) /\ YcP parts records zones fence0 len0).
{ destruct Extra as((Packet&Heat) &SlabE);split;[split;[exact Packet|]|exact SlabE].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
Qed.
End Qbpv.
Module Qbpw.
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
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qb5 Qas Qb48.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yr6)(functions guestAst) &&keeps_key key Yr6 after_block_read&&keeps_key key Yr6(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb49 Qbpv Qlq QeX.
  Theorem Yh2a body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop)(fence0:word 64)(len0:N): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yd2 last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0).
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YFt en last x rv C);[|exact Run].
apply(YFE input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yie body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yh2Z en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns fence0 len0 Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yr6 body=true)by(destruct Kind as[->| ->];assumption).
exact(Yao _ _ G(body,en)C K _ _ Run).
Qed.
End Qbpw.
Module Qbpx.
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
Import QQ QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qb5 Qb43 Qas Qb48.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yr6)(functions guestAst) &&keeps_key key Yr6 after_block_read&&keeps_key key Yr6(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YFt en last x rv C);[|exact Run].
apply(YFE input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yie body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yeog warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yr6 body=true)by(destruct Kind as[->| ->];assumption).
exact(Yao _ _ G(body,en)C K _ _ Run).
Qed.
Import Qb49 QlC.
  Theorem Yh2b input ctxt s0 k en last lower nib rv(hp bs arr:word 64)(floor:N)(b0:state 64 HostMemory.HostMemory)(sources:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en hp ->w2n hp<=w2n Yy ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last -> (forall b len,sources b len ->lo<=w2n b/\w2n b+len<=w2n hp) ->Ycf(sources)b0 en ->Ycf(sources)b0 last.
Proof.
intros D start At Nib lo L F I U P Hp Hi Run Time Inside Kb.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
intros b len x S(Lo&Up);destruct(Inside b len S)as(Lb&Ub).
rewrite<-(Kb b len x S(conj Lo Up)).
apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.
End Qbpx.
Module Qbpy.
Import Qas Qai.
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
Import QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QbO QhW Qc1 Qc7.
Import alignment.
Import Qb5 QaR QaD Qas Qb3.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yr6)(functions guestAst) &&keeps_key key Yr6 after_block_read&&keeps_key key Yr6(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb49 Qlq QeX.
Import Qbpw Qbpx QlC Qae.
  Theorem Yh2c input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop) (b0:state 64 HostMemory.HostMemory)(hp:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->Y7 en bs tx msg fence first ext ->Ycf(sources)b0 en ->Yn en hp ->w2n hp<=w2n Yy -> (forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hp) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yd2 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ Y7 last bs tx msg fence first ext/\Ycf(sources)b0 last.
Proof.
intros owns ext D start At Nib lo L F I U P SlabEn ExtEn Kb Hp Hi Inside Run Time.
pose proof(YdV en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(Yep3 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Ie Run Time)as Ord.
assert(Pre:ext(n2w 88)(w2n bs+80-88))by(left;left;left;left;unfold YbE;right;right;right;right;right;auto).
pose proof(Yh2a after_block_read input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)nib rv ext fence0 len0(or_introl eq_refl)Pre D At Nib L F I U P(conj ExtEn(proj2 SlabEn))Run Time)as WS.
split;[exact(conj(proj1 Ord)(proj2 WS))|split;[exact(proj1 WS)|]].
exact(Yh2b input ctxt s0 k en last lower nib rv hp bs arr floor b0 sources D At Nib L F I U P Hp Hi Run Time Inside Kb).
Qed.
End Qbpy.
Module Qbpz.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD Qb3 QJq QlO QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qb8B Qb88 Qkt Qb8D.
Import QaU Qai.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG.
Import SourceSemantics.
Import Qah Qfq Qbm QeZ QG Qde Qdn Qac QhI Qan QbY Qb9 Qab Qat QfS Qfi Qa0 Qa9 QeO Qdq Qc1 Qc7 Qkv Qas Qb3 QaT QU QZ Qcq QbLY Qbpl Qbpn Qaz QaD.
  Import Qbpu Qbpy Qbpt QLj Qlq QeX QlC QaR.
  Lemma Yh2d {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):Yj v=Yj u ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ Y7 u bs tx msg fence first ext/\Ycf(sources)b0 u ->Yd2 v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ Y7 v bs tx msg fence first ext/\Ycf(sources)b0 v.
Proof.
intros E(Sl&Ex&Kb);split;[exact(Yh2X u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(Ywg u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(Yj v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.
  Theorem Yh2e input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\Y7 s bs tx msg fence first ext/\Ycf(sources)b0 s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr -> (forall b1 m,sources b1 m ->lo<=w2n b1) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\Y7 t bs tx msg fence first ext/\Ycf(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Yh2d s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yh2d s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE&ExE&KbE).
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yh2Y en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF&ExF&KbF).
pose proof(Yh2d fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB&ExB&KbB).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb&_&_&_&Hb&_&Hmax&_&_&_&_&_&_&_&_&_&_&_&_&BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1/\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(Yh2c input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL&ExL&KbL).
exact(Yh2d last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End Qbpz.
Module Qbq0.
Import Qas Qaa.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qag QbY Qab Qbi Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qdq.
Import alignment.
Import QcC Qnr Qkv QaD QaJ Qas Qb3 Qw6 Qbh QbE Qaup QzS QG Qaa Qab Qac Qht Qag.
Local Abbreviation allocation:=(YhT false).
Import QatX QdO Qld Qw6 Qkv Qaup Qb7z Q78 Qmu QeB Qpl QEf QeX.
Import Qb80 QcC QuJ.
  Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU t bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB s hp r) ->(forall r,List.In r old ->YaB t top r) ->Ye3 s bs arr ->Ye3 t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(Yv9 t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.
  Import Qbpq Qlq QeX.
  Theorem Yh2f {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbA s msg ->Ye3 s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye3 t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yeys initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=YeW s hp dir parts records zones).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k S).
- exact(Yon s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YDN s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=YxX parts hp top).
assert(Shape:more=parts \/(more=YqW parts hp top/\w2n hp+24<=w2n top))by(unfold more,YxX;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,YcP parts records zones b k ->YcP more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcW t top dir more records zones).
{ refine(YqC s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yao _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YDN s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YD in Cell;lia. }
assert(OwnBuf:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YD b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YD in Cell;[right|left];lia. }
assert(Fb:forall a,YD bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YD in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YD tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YD in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybl s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YC0 t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(YeZQ s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(Yd7 index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(YlZ s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaB s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Ft;unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(Y2R s t hp top dir parts records zones index(Yd7 index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End Qbq0.
Module Qbq1.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qb5 QfO QaR QaD Qas Qb3 QzS QG Qab Qht Qag QWs.
Local Abbreviation allocation:=(YhT false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YQr)(functions guestAst)=true/\keeps_key(strlit "bs")YQr allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YQr)(functions guestAst)=true/\keeps_key(strlit "ts")YQr allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7y QWs Qae.
  Theorem Yh2g {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->Y7 s bs tx msg fence first(fun b k=>owns b k \/X b k) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) -> (forall hp,Yn s hp ->exists top,Yn t top/\w2n hp<=w2n top) ->Y7 t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(Yeyr initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Sep Run)as(Words&Rt&_).
pose proof Ext as(h&os&fs&ws&H&_&_&_&_&_&_&_&BsS&TsS&_).
destruct(YBr s bs tx msg fence first h _ Ext H)as(old&fresh&warm&Bl&Tr&Wa&Gr&Rec).
destruct(Grow h H)as(top&Ht&Le).
pose proof Rt as(h2&_&_&_&H2&Al2&Max2&_&_&_&_&_&BsT&TsT&_).
unfold Yn in Ht,H2;rewrite Ht in H2;injection H2 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End Qbq1.
Module Qbq2.
Import Base Classical.
Import words.
Import panSem.
Import QdO Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb5 QaT Qat Qae.
Import QBX Qr3 Qau Qfi.
  Theorem Yh2h {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFP s bs pl rows n bo arr tx log buf cell directory floor ceiling -> (forall b len,Yc9 sources b len ->ceiling<=w2n b) ->exists hp index,Yn s hp/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ Yaw index=28/\YaB s hp index/\Yau(YuR(Yc9 sources)buf)index.
Proof.
intros(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold YU;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End Qbq2.
Module Qbq3.
Import Base Classical.
Import words.
Import panSem.
Import QdO Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb5 QaT Qat.
Import QBX Qr3.
Import Qbq2 QZv QcF QcC Qfi Qae.
  Definition Yh2i {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR segs buf)r.
Lemma Yh2j {F}(s t:state 64 F)segs buf:YOA s t ->Yh2i s segs buf ->Yh2i t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp&Hs&Rs&Ns);exact(K hp r Hs Rs Ns). Qed.
  Lemma Yh2k {F}(s t:state 64 F)hp top ix:Yn s hp ->YaB s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->Yn t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->YOA s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:Yo q=Yo ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(Yba t h top q ix(YaQ t h q Rq)(YaQ t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.
  Lemma Yh2l {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:YFP s bs pl rows n bo arr tx log buf cell directory floor ceiling -> (forall b len,Yc9 sources b len ->ceiling<=w2n b) ->Yh2i s(Yc9 sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(Yh2h s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp&ix&H&N&_&R&Ap).
assert(h=hp)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yo r=Yo ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Yba s hp hp r ix(YaQ s hp r Rr)(YaQ s hp ix R)A).
subst r;exact Ap.
Qed.
End Qbq3.
Module Qbq4.
Import Base Classical.
Import words.
Import panSem.
Import QdO Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb5 QaT Qat.
Import QcF QcC Qfi Qae.
Import Qbq3.
  Lemma Yh2m {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:Yn t top ->YaB t top ix ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)) ->Yau(YuR segs buf)ix ->Yh2i t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:Yo r=Yo ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(Yba t top top r ix(YaQ t top r Rr)(YaQ t top ix R)A).
subst r;exact Ap.
Qed.
End Qbq4.
Module Qbq5.
Import Qaup Qas.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qag QbY Qab Qat QfS Qfi Qa9.
Import alignment.
Import alignment.
Import QaR QaD Qas Qb3 Qaup QzS QG Qab Qht Qag.
Local Abbreviation allocation:=(YhT false).
Import QatX QdO Qaup Qb7z.
Import Qb80 QuJ.
Import Qbpq Qlq QeX.
Import Qbq0 Qbq1 Qbq3 Qbq4 QlC Qfi.
  Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->let segs:=sources in let ext:=fun p k=>owns p k \/segs p k in Tables s ->YbA s msg ->Ye3 s bs arr ->Y7 s bs tx msg fence first ext ->Ycf segs b0 s ->Yh2i s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\Ye3 t bs arr/\Y7 t bs tx msg fence first ext/\ Ycf segs b0 t/\Yh2i t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(Yh2f initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final&Rows).
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&SX&Name&Width&Order&Ready&_).
pose proof Ex as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
assert(h=hp)by(unfold Yn in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,YuR segs buf p n ->88<=w2n p/\24<=n/\w2n p+n<=w2n hp).
{ intros p len[S|(-> & ->)];[exact(Bounds p len(or_intror S))|unfold sourceBase in Low;lia]. }
destruct(YeBx initial s t hp ix buf rv segs M Base Root H Al ltac:(lia)Max Width Ready(Kai hp ix H Ready Name)Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Ap&Origin&Words).
pose proof(proj1 Span)as Grow.
assert(Kt:Ycf segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo&End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(Yh2g initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold Yn in P,H;rewrite H in P;injection P as<-;exists top;auto.
- refine(Yh2m t segs buf top(Yd7 ix arrays)Ptr New _ Ap).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
Qed.
End Qbq5.
Module QB0.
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
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD Qb3 QJq QlO QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import Qaw.
Import Qbol Qbpp QuJ Qaz.
Import QzC QbLY QZv Qlq QbLX Qht Qb6r Qb86 Qb8a QMP QB5 Qb8Q Qb8V QOH Qpl QbLd QlC Qkt Qaup Qfi.
Import Qbpz Qbq5 Qbq3 QeX.
Definition Yjo {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop) :=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let segs:=sources in Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ Y7 u bs tx msg fence first(fun b k=>owns b k \/segs b k) /\ Ycf segs b0 u/\ Yh2i u segs buf.
Lemma Yh2n {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(sources:word 64->N->Prop):Yj v=Yj u ->Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->Yjo b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E(S&Ex&K&A).
destruct(Yh2d u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E(conj S(conj Ex K)))as(Sv&Ev&Kv).
exact(conj Sv(conj Ev(conj Kv(Yh2j _ _ _ _(YAG u v E)A)))).
Qed.
Theorem Yh2o input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->Ye3 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YPR s dir buf ->Yru s bs -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YmU m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh2S input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqR s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(Yezx input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yezj s g dir buf En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
destruct(Yh2n s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh2e input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh2j _ _ _ _ Origin Ka)))).
destruct(Yh2n m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M(Yaa _ _ _ D)AR B Low Hi Align Key SlA Sa(YqR m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)as(Sz&_&Ez&Kz&Iz).
exact(Yh2n z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End QB0.
Module Qbq6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QnY QqW Qzj Qbpj Qbpk Qas QeN QZ Qag Qb3 Qaa Qc2 QzC QQ QbO QJ Qau Qat Qo3 QlC Qcv Qa9.
Open Scope N_scope.
Import alignment.
Import Parameters.
Lemma Yh2p {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->YhF s ws bs pl msg X item ->YhF t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yl in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yr7 s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yl;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Ygu s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YD in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Definition Yh2q(pl bs a:word 64):=w2n pl+64<=w2n a/\w2n a+8<=w2n bs.
Lemma Yh2r bs pl rows n bo arr tx log buf fence first packet stop lo a:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->Yh2q pl bs a ->Yew owns lo bs arr buf a.
Proof.
intros owns L A B(Start&End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,Yai,YS,YdP,YbE.
left;left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Yh2s {F}(s t:state 64 F)bs pl msg X tx:Yh2I s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ymf s t tx(Yh2q pl bs) -> (forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg X item ->Ycf(YdL msg item)s t) ->Yh2I t t bs pl msg X.
Proof.
intros(L&ws&item&W&Data)Dom Byte G(_&Keep)Fields.
split;[exact L|exists ws,item;split;[now rewrite G|]].
pose proof Data as(_&_&_&_&_&_&_&High).
refine(Yxv t ws bs pl msg(YdL msg item)X item _(fun b len J _=>High b len J)).
refine(Yh2p s t ws bs pl msg _ item L Dom Byte(Fields ws item W Data) (fun a A E=>Keep a(conj A E)) (Yxv s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
Lemma payload_at_tail {F}(s t:state 64 F)bs pl msg X tx:mapped s ->reached Ybb s Ybf t ->Yh2I s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->Ymf s t tx(Yh2q pl bs) -> (forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg X item ->Ycf(YdL msg item)s t) ->Yh2I t t bs pl msg X.
Proof.
intros M At Payload D B Obs Fields.
refine(Yh2s s t bs pl msg X tx Payload D B _ Obs Fields).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybb s _ _(proj1 M)ltac:(vm_compute;reflexivity)At)).
Qed.
End Qbq6.
Module Qbq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaR QN Qae.
Open Scope N_scope.
Import Ast.
Import QeK Qzj QqW Qbpk QB0 QlC Qat Qb5 QaD Qb3 Qas.
Local Opaque guestAst Yi.
Definition Yh2t {F}(s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl msg X item/\ Y7 s bs tx msg fence first(YdL msg item).
Definition Yh2u {F}(s:state 64 F)(fence:word 64):=forall h ix,Yn s h ->YaB s h ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->forall p k,YV ix p k ->w2n p+k<=w2n fence.
Lemma Yh2v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R(Used:Prop):Yjo s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->Yh2u s fence ->(forall hp,Yn s hp ->w2n hp<=w2n fence+len0) -> (Used ->Yh2t s bs pl tx msg fence first X) ->exists Y:word 64->N->Prop,Yjo s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(fun b len=>R b len \/Y b len) /\ (forall p k,Y p k ->w2n fence<=w2n p/\w2n p+k<=w2n fence+len0) /\ (Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl msg X item/\Y=YdL msg item).
Proof.
intros(Slab&RT&Keep&Kai)Ceiling Limit Seed.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,Y7 s bs tx msg fence first Y/\ (forall p k,Y p k ->w2n msg+176<=w2n p) /\ (Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl msg X item/\Y=YdL msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_&ws&item&W&Data&Live).
exists(YdL msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(YeA s bs tx msg fence first(fun _ _=>False)_ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y&Live&Start&Bind).
pose proof Live as(h&os&fs&ws&H&_&_&_&_&FM&_&_&_&_&_&_&_&_&_&Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(YHp s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k[[S|Z]|B]J.
+exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.
Import Qab Qnc QayT QcF QcC QBX Qbq6 QzC.
Lemma Yh2w {F}(s t:state 64 F)bs pl tx msg fence first X:Yj t=Yj s ->Yh2t s bs pl tx msg fence first X ->Yh2t t bs pl tx msg fence first X.
Proof.
intros E(L&ws&item&W&Data&RT).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(YQ0 s t ws bs pl msg X item L E Data)|].
refine(Yji s t bs tx msg fence first _ RT(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
Lemma Yh2x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:Yj t=Yj s ->YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yh2u t fence.
Proof.
intros E(hp&segments&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&SepI&Floor&FB&Regions&Reads)h ix P R N.
rewrite(f_equal(@globals 64 F)E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(Yba s h hp ix index(YaQ _ _ _(QayT.ready_frame t s h ix(eq_sym E)R)) (YaQ _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.
Import Qbpj QQ QJ QeN Qcv Qag Qo3.
Lemma Yh2y {F}(s t:state 64 F)bs pl tx msg X ws item:mapped s ->reached Ybb s Ybf t ->88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->Ymf s t tx(Yh2q pl bs) ->Ycf(YdL msg item)s t ->Yh2I t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte(_&Keep)High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybb s _ _(proj1 M)ltac:(vm_compute;reflexivity)At));exact W.
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Yxv t ws bs pl msg(YdL msg item)X item _(fun b len J _=>InX b len J)).
exact(Yh2p s t ws bs pl msg _ item L Dom Byte High(fun a A E=>Keep a(conj A E))(Yxv s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End Qbq7.
Module Qbq8.
Import list.
Import pan_commonProps.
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
Import Qau Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT QeN.
Import SiteTracker.
Import Qb86 Q0l Qa9 Qas.
Import Qbog QMF Qat Qau Qaa.
  Lemma Yh2z {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->Yj7 s bs tx msg owns(fun b n=>YU b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready&_)a Cell.
destruct Cell as[C|[C|[C|(r&b&k&I&S&W)]]].
- exists bs,80;split;[unfold YU;lia|exact C].
- exists tx,72;split;[unfold YU;lia|exact C].
- exists msg,176;split;[unfold YU;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_&Ap);specialize(Ap packet len b k Own S);unfold YU in*;lia.
Qed.
  Theorem Yh30 {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->YPh tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(Yh08 tailfin before bs tx msg fence first owns _ Tables(Yh2z tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo&Hi);apply Keep;intros i Li E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YU in Ap;lia.
Qed.
End Qbq8.
Module Qbq9.
Import list.
Import pan_commonProps.
Import QWs.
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
Import Qau Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT QeN.
Import SiteTracker.
Import Qb86 Q0l Qa9 Qas.
Import Qat Qau Qaa.
Import Qbq8 QWs Qae.
  Theorem Yh31 {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):Y7 tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->Y7 before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h&os&fs&ws&H&Ah&Hi&_).
destruct(YBr tailfin bs tx msg fence first h owns Tables H)as(old&fresh&warm&Bl&Tr&Wa&G&Rec).
assert(Hb:Yn before h)by(unfold Yn in*;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(Yh2z tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b&k&Ap&W).
apply Keep;intros i Li E;subst a;destruct W as(Lo&Up);rewrite Yq in Lo,Up by lia;unfold YU in Ap;lia.
Qed.
End Qbq9.
Module QbqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qju Qhe QeK QqW Qzj Qbpj Qbq7 QbOf Qas QT Qag Qb3 Qb7v Qaa QQ Qbq9 QMz Qaf QJ QfF QaR Qau Qo3 QbU Qae Qa9.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Definition Yh32 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:=exists ws item kb,w2n pl+64<=w2n ws/\YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycm s ws bs/\YlC pl bs msg item/\ forall b len,YdL msg item b len ->YU b len packet 96.
Lemma Yh33 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop dir:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yh32 s bs pl rows n bo arr tx log buf msg fence first packet ->Yh2t t bs pl tx msg fence first(YSQ t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World(ws&item&kb&PW& (Live&_&_&hp&old&fresh&warm&Layout&Away) &Placed&Loc&Gap).
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
destruct Layout as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&G&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,YdL msg item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Ready as(Base&_&Wide&R).
intros b len(J&_);exact(Yh1 s hp _ _ _ _ R Base Wide b len J). }
assert(RH:Y7 s bs tx msg fence first(YdL msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k(J&_)C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=YHp s bs tx msg fence first owns(fun _ _=>False) (YdL msg item) (YeA s bs tx msg fence first(fun p k=>owns p k \/False)_ RT ltac:(intros b k[J|[]];exact J))RH).
pose proof(Yh31 s t bs tx msg fence first _ packet(w2n stop-w2n packet)RU(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:YhF s ws bs pl msg(YdL msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(Yxv t ws bs pl msg(YdL msg item)_ item _ _).
+refine(Yh29 s t ws bs pl msg _ item L D Byte _ _ Data).
*intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold YD in C;unfold YU in Apart.
rewrite Yq in C by lia;lia.
*intros a _ E;apply Keep;intros i I Eq;subst a;rewrite Yq in E by lia;lia.
+intros b len J _;destruct(Bounds b len J)as(Start&Size&Top).
left;refine(conj Start(conj Size(conj _(conj(Gap b len J)_)))).
*intros q Q;unfold Yn in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as<-;exact Top.
*right;pose proof(proj2 J);lia.
- exact(YeA t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma Yh34 {F}(sys after tailfin before:state 64 F)child:mapped sys ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached sys_body sys Yec before ->FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(Yaf _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)At)as(Safe&Key).
rewrite(Yao _ _(proj1 decoder_keeps_ws)(YaA,after) (YN _ _(proj1 M)_ _ At)Safe _ _ Child);cbn[snd];rewrite Key.
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)sys_body sys _ _(proj1 M)ltac:(vm_compute;reflexivity)Tail)).
Qed.
End QbqA.
Module QbqB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QT Qag QQ QJ QfF Qa9.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import QbqA QYN QnY Qdu Qag Qlx Qm2 Qab QQ.
Lemma Yh35 {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:mapped s ->evaluate(YoO,s)=(None,t) ->Yj last=Yj t ->Yh32 s bs pl rows n bo arr tx log buf msg fence first packet ->Yh32 last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E(ws&item&kb&PW&Prefix&Placed&Loc&Gap).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YO6 s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Ynv \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoO=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(YzN ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix).
+exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
+exact(eq_trans(f_equal(@be 64 F)E)B).
+intros a _;now rewrite Mem.
- destruct Placed as(lo&hi&L&Forest).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Older&_) &_).
exists lo,hi;split;[exact L|].
refine(Yr7 s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End QbqB.
Module QbqC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkZ QT QarE QaF QcO FrameIterationWork QaX Qay QaC QJ Qab QbG QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Section Resume.
Context {F:Type}.
Definition resumed(p:prog 64)(x t:state 64 F):Prop:=exists y,evaluate(p,x)=(None,y) /\Yj y=Yj t/\clock y=clock t/\ forall name,name=strlit "done" \/name=strlit "go" ->FLOOKUP(locals y)name=FLOOKUP(locals x)name.
Lemma Yh36 g p q x z t:child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.
Lemma Yh37 key sh e p x z t:key<>strlit "done" ->key<>strlit "go" ->child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge(y&Eval&Fr&T&Keys).
inversion Edge;subst;exists(YcX x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_|- _=>rewrite H end.
match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold YcX;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Lemma resume_dispatch(x t:state 64 F):code x=Yi ->evaluate(Yz,x)=(None,t) ->resumed Yz x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(Yaz YA Yz x)as(k&W).
destruct(YVI x t Run)as(b&B).
destruct(YhL _ _ _ _ C B Run W)as(z&j&J& [(rv&R& -> &_)|(exn&h&R&Handler&H&_)]).
- reflexivity.
- destruct(YCb _ _ _ _ _ Handler H)as(vs&pc&ls&sh&rv&fin&n&_&_&_&_& -> &_).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.
Lemma Yh38 {F}(x z:state 64 F)p:child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=YaZ x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_|- _=>injection H as<-;reflexivity end. Qed.
Lemma Yh39 {F}(u x y:state 64 F):follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->resumed Yex(YaZ u)y.
Proof.
intros R Code Run.
destruct R as(q&a&Q&A&R);injection Q as<-.
destruct R as(q&b&Q&B&R);injection Q as<-.
assert(a=YaZ u).
{ exact(Yh38 _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct R as(q&c&Q&C&R);injection Q as<-.
destruct R as(q&d&Q&D&R);injection Q as<-.
destruct R as(q&e&Q&E&R);injection Q as<-.
destruct R as(q&f&Q&F0&R);injection Q as<-.
destruct R as(q&g&Q&G&_& ->);injection Q as<-.
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(Yh37(strlit "err")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)G L0)as L1.
pose proof(Yh36 _ _ _ _ _ y F0 L1)as L2.
pose proof(Yh37(strlit "pc")_ _ _ _ _ y ltac:(discriminate)ltac:(discriminate)E L2)as L3.
pose proof(Yh36 _ _ _ _ _ y D L3)as L4.
exact(Yh36 _ _ _ _ _ y C L4).
Qed.
End QbqC.
Module QbqD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcj QaU QbqC QT QU Qbg QarE QaF QcO FrameIterationWork Qa3 QaX Qbp QaP QaH Qb7 Qay QaC Qaf QJ Qab Qahj QY QN QG Qao QbI6 Q1X.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yh3A {F}(u x y:state 64 F):follows_route dispatch_edges YR u Yz x ->code x=Yi ->evaluate(Yz,x)=(None,y) ->exists z,evaluate(YR,u)=(None,z) /\Yj z=Yj y/\ clock z=clock y/\eval z Yap=eval u Yap.
Proof.
intros Path Code Call.
destruct(Yh39 u x y Path Code Call)as(v&Step&Frame&T&Keys).
assert(Done:Ya v(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Keys _(or_introl eq_refl));apply YaS. }
assert(Skip:evaluate(Ybo,v)=(None,v)).
{ cbv[Ybo YR Yh guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with|- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false.
rewrite evaluate_eqn;reflexivity. }
exists(YcX u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq Yex Ybo),u)=(None,YcX u v(strlit "done"))).
assert(Both:evaluate(Seq Yex Ybo,YaZ u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold YaZ,set_var in Both;rewrite Both;match goal with|- context[bool_decide ?D]=>rewrite(proj2(bool_decide_spec D)eq_refl)end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[Yap eval];unfold YcX;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite(Keys _(or_intror eq_refl));cbn[YaZ set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yh3B {F}(head last x:state 64 F)j:frame_trace(Ydf head)last j ->Qbp.driver_prefix head x ->exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k&T);inversion T;subst.
- unfold Yam in On.
match goal with H:eval _ Yap=_|- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _|- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.
Theorem Yh3C {F}(start sys head x y last:state 64 F)rv:code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->exists z,Qbp.driver_prefix head z/\Yam Yap z=true/\Yj z=Yj y/\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(YdXx _ _ _ _ system_body start sys x dispatch_iteration_route ltac:(vm_compute;reflexivity)C Base(reached_trans _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(YfeM start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YYb sys h head(YN _ _ C _ _ Base)Visit Hd)).
subst h iter.
destruct(Yh3A _ x y R(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Base(reached_trans _ _ _ _ _ _ Hd At)))Run)as(z&Step&Frame&T&Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(Yaz YA driver head)as(k&Work).
destruct(Yai4 _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh3B head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(Yfo pre On)as(w&G&Pos&_).
change(eval(dec_clock pre)Yap=Some(ValWord w))in G.
match goal with H:eval _ Yap=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
Lemma Yh3D {F}(head z:state 64 F)lower:lower<=clock(snd(evaluate(driver,head))) ->Qbp.driver_prefix head z ->Yam Yap z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(Yfo z On)as(w&G&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _(Yck head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(YaP _ _ _ _ Iter)as End.
destruct(evaluate(YR,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End QbqD.
Module QbqE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qb5p Qbp Qa3 FrameIterationWork QaP QcO QaH QJ QT QN Qav QTR SiteTracker Qeh Qcf Qca QjJ Qab.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f[])_))_=>bool_decide(x=strlit "done" /\f=strlit "frame_epilogue") |_=>false end.
Definition Yh3E:=Eval vm_compute in call_closure 5000[](Qeh.callees YR).
Definition Yh3F:=Ydz Yh3E.
Local Example iteration_scope:forallb(YaD finish_header Yh3F)(functions guestAst)=true/\ forallb(YaD(fun _=>false)Yh3F)(functions guestAst)=true/\ excludes_site(fun _=>false)Yh3F YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma Yh3G {F} p(s t:state 64 F):forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s Ybo t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.
Theorem Yh3H {F}(head mid:state 64 F):code head=Yi ->reached driver head Ybo mid ->exists x,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(Yex,YaZ(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(Yetl head _ mid At)as[(Bad&_)|[(Bad&_)|[Bad|[(Bad&_)|(x&Past&On&Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks&Calls&Safe).
assert(Cx:code(dec_clock x)=Yi).
{ change(code x=Yi);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E)IH). }
pose proof(YMt _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo))(dec_clock x)Ybo mid)in L.
apply Ymr in L as[(Bad&_)|(v&V&_&L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
apply YdW in L as[(Bad&_)|[Wrong|(u&Step&End)]];[discriminate Bad|exfalso;eapply Yh3G;[|exact Wrong];vm_compute;reflexivity|].
apply YEw in End as[(_& ->)|(w&Guard&Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(Yh3G _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End QbqE.
Module QbqF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp.
Lemma Yh3I {F}(s x z:state 64 F)j:frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End QbqF.
Module QbqG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbqD Qgl QT Qdz QcO FrameIterationWork Qa3 Qbp Q6q QaP QaH Qb7 Qay QaC QJ Qab QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Import QaF QbqF Qlx QaU Qcj QsB QbS QkJ Qaf.
Lemma Yh3J {F}(s t:state 64 F)k:k<>strlit "go" ->FLOOKUP(locals(YcX s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold YcX;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];repeat match goal with|- context[decide ?P]=>destruct(decide P);[congruence|]end;reflexivity.
Qed.
Lemma Yh3K {F}(head last:state 64 F)rv:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->exists x mid ep fin,Qbp.driver_prefix head x/\Yam Yap x=true/\ clock last<clock x/\Yj mid=Yj x/\ evaluate(Qdz.epilogue_call,mid)=(None,ep) /\ evaluate(YoO,ep)=(None,fin) /\Yj last=Yj fin.
Proof.
intros C Run;destruct(Yaz YA driver head)as(k&Work).
destruct(Yai4 _ _ _ _ Run Work)as(z&j&Trace&E&_).
assert(Off:eval z Yap=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(Yh3I head(Ydf head)z j Trace(prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[Yap eval Ydf set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(Yfo x On)as(w&Guard&Pos&Cl).
pose proof(Yck head _ Past)as Here.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(Yce,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=Yi)by exact(YN _ _ C _ _(Yck head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[Yap eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(YbN0(dec_clock x)z Cx Step)as[(mid&fin&Sel&Done&Frame&Finish&Eq)|(pc&u&_&Call&Eq)].
+destruct(YeuV mid fin Done Finish)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
*exfalso;apply NotGo;rewrite Eq;unfold YcX;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(YfQX(strlit "go")Ygx eq_refl _ _ _ Arm Logic.I), (YfQX(strlit "go")Qdz.epilogue_call eq_refl _ _ _ Epi Logic.I), (YfQX(strlit "go")Yex eq_refl _ _ _ Sel Logic.I);cbn[YaZ set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exfalso;apply NotGo;rewrite Eq;unfold Yku.
do 3(rewrite Yh3J by discriminate).
rewrite(YfQX(strlit "go")Yz eq_refl _ _ _ Call Logic.I);cbn[Ybp YaZ set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbqG.
Module QbqH.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 Qau QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaJ Q2U QBC QaL QZ Qe6 QKz.
Import lemmas.
Import Qbh Qaa.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:Ybl s hp r ->YiB s(Yo r)key ->memaddrs t=memaddrs s ->(forall b n a,YV r b n ->YD b n a ->memory t a=memory s a) ->YiB t(Yo r)key.
Proof.
intros(Base&Width&Wide&Rep)(i&count&keys&stride&ord&j&C&I&K&S&O&L& ->)Dom Keep.
pose proof(YcE s hp _ _ _ _ Rep Base Wide(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Head).
destruct Rep as(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_).
destruct Lay as((_&_&_) &_&_&Pc&_&_&_&_&_&Count&Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as<-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->Yan s(Yo r)off v ->Yan t(Yo r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Keep(Yo r)88 _(or_introl(conj eq_refl eq_refl)));[exact V|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia)C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia)K)|split;[exact(Slot 8 _ ltac:(lia)S)|split;[exact(Slot 48 _ ltac:(lia)O)|split;[|reflexivity]]]]]].
rewrite(Keep(array_order(table_arrays_at r)) ((Yde(table_arrays_at r)+1)*8)_(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold YD,Yf8;rewrite Eq;split;rewrite<-(n2w_w2n i)at 1;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panLang.
Import QeN.
End QbqH.
Module QuN.
Import panProps.
Import QaT QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qat Qa9 QaL Qab QT QJ.
Open Scope N_scope.
Import QbqH QaL Qbof Qbog Qboq QaR QayF.
Definition YjN {F}(s t:state 64 F)tx:=memaddrs t=memaddrs s/\be t=be s/\YPh s t tx.
Lemma YQ7 {F}(s:state 64 F)tx:YjN s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma YER {F}(s u v:state 64 F)tx:Yj v=Yj u ->YjN s u tx ->YjN s v tx.
Proof. intros E(D&B&Field&Keep);split;[exact(eq_trans(f_equal(@memaddrs 64 F)E)D)|split;[exact(eq_trans(f_equal(@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>Yl z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma YIT {F}(s u v:state 64 F)p res tx:YjN s u tx ->evaluate(p,u)=(res,v) ->YPh u v tx ->YjN s v tx.
Proof. intros(D&B&O)Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv&_&Bv&_);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(Yh0A s u v tx O D B Next))). Qed.
Lemma Yh3L {F}(s u v:state 64 F)bs tx msg fence first owns addr:Y7 s bs tx msg fence first owns ->YjN s u tx ->YjN s v tx ->Ynr u tx addr ->Ynr v tx addr.
Proof.
intros(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (Du&Bu&U) (Dv&Bv&V) (tab&Slot&Key).
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Cell&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yo src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=Yo src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(Yo src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(Qbof.indexed_row_key_segment_frame u v hp src addr(Yh09 s u tx hp src U Du Bu Ready Fld)Key(eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End QuN.
Module QbqI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeN QaX QJ QT Qab QU Qayf QKz Qa9 Qat QaJ Q86.
Open Scope N_scope.
Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:Ybl s hp item ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "ordinal")index ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;value])),t) ->exists key,addr=ValWord key/\YiB s(Yo item)key.
Proof.
intros Ready T I Run;destruct Ready as(_&_&_&_&_&_&_&_&count&next&live&slots&Lay&_&_&_&_&_&Shape).
destruct Lay as(_&_&_&_&_&_&Stride&Keys&Nodes&Count&Order).
destruct(Yblb _ _ _ _ _ _ T I Count Run)as[Bad|(Below&Tail)];[discriminate Bad|].
destruct Shape as[(-> &_)|(_&root&tag&Tree&_)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows index Below)as(leaf&Selected&Live).
destruct(YeNL _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_&Values)];[discriminate Bad|].
injection Values as Key Value;exists(array_keys(table_arrays_at item)+leaf*n2w(Qat.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qat.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End QbqI.
Module QbqJ.
Import QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QRC Qaye Qayg QeN Qgc Qat Qa9 QaL Qab QG QN QT Qaf QJ.
Open Scope N_scope.
Import QaJ QalV QKz QaL QuN Qbog Qboq QaR QayF QbqI.
Definition reusable_item_returns_indexed_address {F}:=@QbqI.reusable_item_returns_indexed_address F.
Theorem Yh3M {F}(initial s scan:state 64 F)bs tx msg fence first owns:code initial=Yi ->reached QG.entry_call initial Ybf s ->reached Ybf s YgN scan ->Y7 s bs tx msg fence first owns ->YjN s scan tx ->exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\Ynr scan tx addr.
Proof.
intros Code Root At(hp&os&fs&ws&H&Al&Lim&Block&Tx&Bound&Top&Fit&Bs&Ts&Bl&Tr&Wa&G&_) (D&B&Snapshot).
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&J& (Slot&_)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(Yan s tx 32(Yo src))in Slot.
pose proof(Yh09 s scan tx hp src Snapshot D B(proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(YN _ _ Code _ _ Root)as C.
destruct(YeNE Ybf initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
pose proof(YeNI s y tx(Yo src)C Ts Slot Y)as Tab.
destruct(YeNN y(strlit "outer")(strlit "i")ls rt(Yo src) (YN _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybl(set_locals ls(dec_clock y))hp src).
{ apply(Ydgd scan _ hp src R);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr& -> &Indexed).
exists addr;split;[exact Address|exists(Yo src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(YiB(Yj scan)(Yo src)addr);rewrite Frame;exact Indexed.
Qed.
End QbqJ.
Module Qtz.
Import Qpa QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QRC Qaye Qayg QeN Qgc Qat Qa9 QaL Qe6 Qfg Qab QU QG QN QT Qaf QJ.
Open Scope N_scope.
Import Qayh Qb5v QaJ QalV QaL QbqJ QuN QBA Qks Qfu Qyg QaR.
Definition Yhu {F}(s:state 64 F)tx hp outer sources:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yan s tx 32(Yo outer) /\ YaT s hp outer/\Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF sources).
Lemma Yh3N {F}(s:state 64 F)tx hp log kbuf outer sources:YnR s tx hp log kbuf outer sources ->Yhu s tx hp outer sources.
Proof.
intros(Ts&Slot&_&_&_&_&_&_& (R&_) &T).
exact(conj Ts(conj Slot(conj R T))).
Qed.
Lemma YME {F}(s t:state 64 F)tx hp outer sources:Yhu s tx hp outer sources ->YjN s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yhu t tx hp outer sources.
Proof.
intros(_&Slot&R&Terminal)(Dom&Byte&Outer)Ts.
pose proof(proj2 Outer hp outer(proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D&Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(Yfc s t hp outer R Dom Byte Words)(Y0q s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem Yh3O {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:code initial=Yi ->reached QG.entry_call initial Ybf s ->reached Ybf s YgN scan ->Y7 s bs tx msg fence first owns ->Yhu s tx hp outer sources ->YjN s scan tx ->Ya scan(strlit "inner")inner ->exists row,List.In row sources/\Yo row=inner/\Yaw row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh3M initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(Yfc s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(Y0q s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeHZ scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YN _ _ Code _ _ Root)as C.
destruct(YeNE Ybf initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeNI s y tx(Yo outer)C Ts Slot Y)as Tab.
destruct(YeNN y(strlit "outer")(strlit "i")ls rt(Yo outer) (YN _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybl(set_locals ls(dec_clock y))hp outer).
{ apply(Ydgd scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(YeuL _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yan scan(Yo outer)24 count/\w2n i<w2n count/\memory scan(Yf8(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(Yb6(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeNO(Yj scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End Qtz.
Module QbqK.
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
Import Qas QyS QeG.
Import ProtectedGlobal.
Import Qb5r QBm Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
Import panLang.
Import QT QN Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork Qbc.
Import Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab Qkz Qb63 Qb64 Qb62.
Import Base.
Import panSem.
Import QBm QaQ Qas QeN Qat Qa9 Qab QN QT QJ.
Import panProps.
Import QaT.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import Qat QaQ QdO QavI Qef QaT QeN.
Import Qaww SiteTracker.
Import Qb86 Q0l Qa9 Qas Qbe QT Qap QN Qa7 Qum Qbc QbM Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import ProtectedGlobal Qww QJ.
Import Qb66.
Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
    End DriverReturnLive.
End QbqK.
Module QbqL.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qby QaD Qab.
Import QJ QaJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas QeG.
Import ProtectedGlobal.
Import Qb5r Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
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
Import Base.
Import panSem.
Import QDW QeR QaQ Qas QaD QcF Qve Qb9a Qb5j QeN Qat Qa9 Qab QN QT QJ QaJ QBA Qyg.
Import panProps.
Import QaT.
Import list.
Import pan_commonProps.
Import QeR.
Import lemmas.
Import alignment.
Import Qat QaQ QdO QavI Qef QaT QaJ QcF QeN QaD.
Import Qaww SiteTracker.
Import Qb86 Q0l Qa9 Qas Qbe QT Qap QN Qa7 Qum Qbc QbM Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import ProtectedGlobal Qww QJ.
Import Qb66 Qb5j Qk2 Qlc.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbc QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import QBA QaD QcF.
Import QiN QTA QaQ Qyg QDW Qve QeR QjJ QCJ QRY Qby Qa9 Qat QaJ QT QN Qha Qab QaT QJ Qef.
Import SiteTracker.
Import Permutation.
Import QiN QaQ.
Import Qyg QbqK Qb5j.
  Theorem Yh3P {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:Yeta s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->exists hp outer sources,YnR s tx hp log kbuf outer sources/\ (forall ptr,YgF sources ptr<->YgF prior ptr) /\ (forall row,List.In row sources ->Yaw row=32 ->List.In row L) /\ (forall row,List.In row sources ->w2n tx+72<=w2n(Yo row)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ forall h old fresh warm,Yhe s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->forall row,List.In row sources ->Yaw row=32 ->Ybl s h row/\ Yau(YIv(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row/\ forall b len,YV row b len ->w2n bs+80<=w2n b.
Proof.
intros(_&_& (hp&outer&sources&Reg&_&_&Dir&_&_&Hist) &_&Lay0&_&Ext&Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&_&Pw) &_);exact Pw|]]]]].
- intros row I Width;destruct(Cv _(proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q&J&Addr).
pose proof Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
destruct(YE6 s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq&_).
assert(q=row)by exact(Yba s heap hp q row Rq(proj1(proj1(Rows row I)))Addr);now subst q.
- intros h old fresh warm Lay row I Width.
destruct Dir as(_&_&_&_&_&_&_&_& (_&_&Rows&_) &_).
assert(Registered:YgF prior(Yo row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q&J&Addr).
destruct(YE6 s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq&Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(Yba s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(Yf33 s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext(in_or_app _ _ _(or_introl J))Seg).
Qed.
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
  End FlooredReturnLive.
End QbqL.
Module QbqM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QZ QeR Qm2 Qve Qab QlC QbqL Qvo Qtz Qr3 QuN Qb5j Qas Qlx Qae QJ Qag QQ QaD Qat QbqK.
Open Scope N_scope.
  Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Variable Good:table_instance ->Prop.
Definition Yh3Q(live:state 64 F)(lo:N):=exists L,YbN live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ forall r,List.In r L ->Good r.
Theorem Yh3R(t live:state 64 F)(lo:N):Yh3Q live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->exists hp0 outer sources hp old fresh warm,Yn live hp0/\Yhu t tx hp0 outer sources/\Yhf t hp0 sources(Yc9 sources) /\ (forall row,List.In row sources ->Yaw row=32 ->Good row) /\ (forall row,List.In row sources ->w2n tx+72<=w2n(Yo row)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ Yhe live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yaw row=32 ->lo<=w2n(Yo row) /\ Yau(YIv(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row/\ forall b len,YV row b len ->w2n bs+80<=w2n b.
Proof.
intros(L& (prior& (rn&Nk&Cap&D&Tg& (hp&old&fresh&warm&Lay0) &O&E&Cv) &Fl) &All)Mem Dom Byte Ts.
assert(W:Yeta live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(Yh3P live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0&outer&sources&Dir&Reg&Included&Floor&Pair&Sep).
destruct W2 as(_&_&_&_&Lay&_).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,Ycf X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:YjN live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold Yl;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_&_&_&_&HpL&_);exact HpL|].
split;[exact(YME live t tx hp0 outer sources(Yh3N _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(YgI3 live t hp0 sources _(YgI1 live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_&A&Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma Yh3S(t:state 64 F) (lo:BinNums.N): (Yh3Q t lo \/exists ep fin,mapped ep/\Yh3Q ep lo/\evaluate(YoO,ep)=(None,fin) /\Yj t=Yj fin) ->exists live:state 64 F,Yh3Q live lo/\memory t=memory live/\memaddrs t=memaddrs live/\be t=be live/\ FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep&fin&Me&Pe&RunR&E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom&_&Byte&_).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)YoO=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yao(strlit "heap_ptr")(fun _=>false)_(YoO,ep)(proj1 Me)KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal(@memory 64 F)E)(YO6 _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal(@memaddrs 64 F)E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal(@be 64 F)E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal(@globals 64 F)E))Hk).
Qed.
End FlooredReturnLive.
End QbqM.
Module QbqN.
Import Q2V.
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
Import QN QQ QA1 Qas QT Qcs Qdu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbS0 Qup Qno QaE Qab QJ QzL QcK FrameIterationWork.
Import QbSF QE5 QbWs Qbbm Qbbx QbSK QaQ QbqB QbqG QbqA Qzj Qe5 QcD Qau Qbp QaH Qcj Qac QaP Qa3.
Import QbqM Qat QYN Qag Qm2 Qdu Qlx Qju.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yay last ws item ->Yau(YV row)item.
Lemma Yh3T {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:mapped s ->evaluate(YoO,s)=(None,t) ->Yj last=Yj t ->YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yay last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal(@memory 64 F)E)(YO6 s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Ynv \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoO=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(proj1(YzN ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s last(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl))_ _ _ Prefix)).
- exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
- exact(eq_trans(f_equal(@be 64 F)E)B).
- intros a _;now rewrite Mem.
Qed.
Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout:= (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Theorem Yh3U endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yj tailfin=Yj endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->G x/\Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\exists kb,Layout x kb) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,Yay x ws item ->forall b len,YdL msg item b len ->YU b len packet 96) ->Yh32 tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin,mapped ep/\ Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(Yh3K head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&kb&Cx).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YzM;[exact Frame|exact Live]. }
pose proof(Yj6 start x mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Cx)as Cm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
destruct(YgWU start mid ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Addr Epi High Pass Pres Cm)as(Ce&ws&item&Old&New&Loc).
pose proof(YI _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w&q&L&_&_&_&_&Prefix&Gap&Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(Yh3T ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(Yh35 ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet(YI _ _ _ _ Epi M)Root(eq_trans Exit End)).
destruct Ce as(w&q&_&_&PW&Placed&Location&Prefix&_).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia)ws item).
change(Yay(Yj x)ws item);rewrite<-Frame;exact Old.
Qed.
End Exit.
End QbqN.
Module QbqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavX QnL Qab6 Qau Qdw QaD Qas QMz ProtectedGlobal Qa4 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qava Qb5J Qb5Q Qb5R Qb5S Qb6G.
  Theorem Yh3V {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ylp,s)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbU k _(YbM k 5)Ylp(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd48 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YU;right;lia.
+unfold YU;right;lia.
+unfold YU;right;lia.
+intros a _;exact(Keep a).
- refine(Yeuv s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+exact(YbU(Qb5.Yag true)_(YbM _ 5)Ylp ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
Qed.
End QbqO.
Module QbqP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdw Qacp Qb5 Qcx Qas QaL QFD QaD Qby Qm6 Qgk Qof Qig Ql4 QfF QaH QDF QFz QyW Qbr QxH Qij Qa4 Qdg Qch QaG Qaj QUd Qbb Qae QZ QN QT QJ QQ Qac QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5J Qb5Q Qb5R Qb5S Qb6D Qb6F.
  Theorem Yh3W {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YD1 false s s t(ValWord child) \/exists raised dispatch ended val finish, (reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ raised val,ended) /\Yj finish=Yj ended/\ YD1 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ YgJ dispatch msg bs/\YdH dispatch child msg/\ Ya6 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV dispatch bs tx msg fence first owns/\ Ypw dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ reached Ya4 depth YaN dispatch/\Yj dispatch=Yj depth)) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbH _ _ _ _ Depth)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(Yeuq s depth hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yag false))Globals) (f_equal(fun g=>FLOOKUP g(Yag true))Globals))as Kept.
destruct(@Yeus F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(YpP dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:YgJ dispatch msg bs).
{ change(YgJ(Yj dispatch)msg bs);rewrite Frame;change(YgJ depth msg bs).
unfold YgJ,Yl in*;now rewrite Mem. }
assert(WarmHandle:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg).
unfold YdH,Yl in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yl dispatch child 112=Word msg)by(change(Yl(Yj dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yan s msg 152 first ->Yan dispatch msg 152 first).
{ intros Slot;change(Yan(Yj dispatch)msg 152 first);rewrite Frame.
change(Yan depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yl in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbU _ _(@Yoh F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd8I depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End QbqP.
Module QbqQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qas Qb5 QMq QkI QaX QN QT QJ Qab Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Q9v Qb5Q Qb5R Qb5S.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
End QbqQ.
Module QbqR.
Import Qai.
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
Import QY QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan QbY Qb8 QfU QcM Qd5 QdK Qab Qaz Qgg Qat Qcd QfS QbO.
Import alignment.
Import QhF Qp9 QdO QeH QeX Qaz Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcM QfU QG Qd5 Qb8 QdK QaiF Qcd QJ QN QT Qab QY Qai Qan Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5W Qb5U Qb5D.
  Theorem Yh3X input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y09 Yk2 b Yof first sys) /\ YE9 first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\ YJT first bs pl rows n bo arr/\ YetB first bs arr/\builder_indices_apart first/\ exists hp directory parts buf,YetD first hp parts(fun _=>False)(fun _ _ _ _=>False) /\ YcW first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ YxE directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y66 first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcP parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcP parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye4y first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YetF first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(YetC first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
split;[exact(proj2(YetC first bs pl rows n bo arr ltac:(lia)ltac:(lia)Prepared))|].
exists front,directory,(Q5B.Y9V directory last front),buf;exact Catalog.
Qed.
End QbqR.
Module QbqS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qcx Qat Qas QkW Qaz Qio QbE Qc2 QbO Qa0 QaT QcH Qau QeO Qab QZ QU QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5J Qb5K Qb5Q Qb5R Qb5S.
  Theorem Yh3Y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let addr:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(Yest s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Ycz8 en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(Yesu en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yo item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya6(Yj t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(Yest fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QbqS.
Module QbqT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QfP QWK Qd8 Qdw QaD Qas Qb5 Qby Qap QbQ QQ QN QT QJ ProtectedGlobal Qa4 Qh6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5J Qb6H.
Definition Yh3Z:= [strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)Yh3Z=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh3a {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeE4 s t child rec ret hp Yh3Z handler_catalog_keys_pair ltac:(intros k I;cbn[Yd8w Yh3Z List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(Yeuw s t hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QbqT.
Module QbqU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawV Qck QaM QaB Qdw Qb5 QaD Qas Qby QfF QaH Qah Qac QN QT QJ QQ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb5J Qb6H.
Theorem Yh3b input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\ YaV u bs tx msg fence first owns/\ Ypw u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFs input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(Yeuw s u hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl) (f_equal(fun g=>FLOOKUP g(Yag false))Gl) (f_equal(fun g=>FLOOKUP g(Yag true))Gl)).
Qed.
End QbqU.
Module QbqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qas Qb5 Qadk Qap Qa4 ProtectedGlobal QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yh3c:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)Yh3c=true.
Proof. vm_compute;reflexivity. Qed.
End QbqV.
Module QbqW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QacQ Q0d Qcx Qas Qap Qaa Qae QQ QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S Qb6E.
  Theorem Yh3d {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd73 fee,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Yet6 s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbqW.
Module QbqX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb5 QacX QacZ Qacr QacP Qig Qch Qap Qaa Q2D ProtectedGlobal Qa4 QZ Qdw QaD Qas Qae Qab Qai QaQ Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaw1 Qb5J Qb5Q Qb5R Qb5S Qb6E Qb6H.
  Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false;Yag true].
Example delegated_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 0)YpI)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 6)Ygq)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yer child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaN en p s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbU k _(YbM k depth)p(Check k In)s t _(YN _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yeux s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem Yh3e(s t:state 64 F):reached YaN en YpI s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YpI,s)=(None,t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd7a en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yh3f(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->reached YaN en Ygq s ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd7d start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YVG start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QbqX.
Module QbqY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauj Qr5 QuW Qgq QeB QdO Qio Qcx Qas Qaz QbV Qa9 Qat Qau Qbe Qae Qu4 Qb9 Qah QN QT QJ QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5E Qb5F Qb5J Qb5Q Qb5R Qb5S QbqS Qb6E QbqX.
  Lemma Yh3g {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let key:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n key)52 ->Ya6 t bs pl rows n bo arr tx log builder/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YDN s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y9m s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeAD s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeAN s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(Yesg s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Full)as(sitem&SName&_&SOrder&SReady&_).
refine(Yesn s t hp hp directory parts parts records zones ceiling item sitem Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _ SName ltac:(now rewrite Globals)SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydw s hp item b len Ready Seg)as(L&H).
apply Around;right;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes sitem)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydw s hp sitem b len SReady Seg)as(L&H).
apply Around;right;lia. }
Qed.
Theorem Yh3h input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeBm s t(YE bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(Yh3g s t bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yh3g s u bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yh3Y u mid bs pl rows n bo arr tx log buf cell directory floor ceiling Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(Yh3g mid t bs pl rows n bo arr tx log buf cell directory floor ceiling Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End QbqY.
Module QbqZ.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxc QeH QeB QdO Qb5 Qcx Qas Qat Qau Qa9 Qae Qc1 QhW Qh9 Qc7 QGw Qan Qah Qai QN QT Qaf QJ QQ QG Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5A Qb5F Qb5J Qb5Q Qb5R Qb5S Qb5H Qb6E QbqX.
  Theorem Yh3i input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->Ypw en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ypw last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeW en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(Yesp input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeW en hp directory parts records zones b len ->forall a,YD b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yon en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(proj1 Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
destruct(proj1(proj2 Ix)hp os fs(proj1 Dir)Bs Tx Group)as(sitem&SName&_&_&SReady&SApart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(Yag true)=FLOOKUP(globals en)(Yag true)).
{ exact(Yao _ _(proj1 witness_preserves_storage_index)(after_block_read,en)Code(proj2 witness_preserves_storage_index)_ _ Run). }
refine(Yesn en last hp top directory parts parts records zones ceiling item sitem Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last hp top _ _ _(table_lanes sitem)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(SApart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End QbqZ.
Module Qbqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QLG QaD Qas QeO Qaz QHD Qc7 Qkt QaB QaU Qab QaY QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qavn Qb5Q Qb5R Qb5S Qb6F QbqX Qb6E.
  Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop) (AtFrame:forall s t,Yj t=Yj s ->Catalog s ->Catalog t) (TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->Catalog t) (BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t) (s t:state 64 F)addr rv:mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Catalog en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem Yh3j ceiling(s t:state 64 F)addr rv:mapped s ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (Yeus bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (Yeut bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling) (Yeuu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End Qbqa.
Module Qbqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLG Qavn QaD Qacp QZi QdO Qas Qaz QyJ Qb9 Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qavp Qb5Q Qb5R Qb5S Qb6F QbqX QbqZ Qb6E Qbqa.
  Theorem Yh3k input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yh3j bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd7H input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yh3i input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qbqb.
Module Qbqc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavp QLG Qu2 Qfv Qaw QaD QDS Qby Qacp Qas Qaz Qb9 Qah Qan QbC Qab Qic Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qavq Qb5P Qb5Q Qb5R Qb5S Qb6F QbqX Qbqa Qbqb Qbjg Qb6E.
  Theorem Yh3l input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@Yeus HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yh3k input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YpP b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(Ygqb start b mid hp M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YJ2 b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Yet6 b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End Qbqc.
Module Qbqd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavq QLG Q2i QaD Qba Q77 Qig Qacp Qas Qaz Qb9 Qah Qan Qfv Qic Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Import Qavt Qb5J Qb5Q Qb5R Qb5S Qb6F QbqQ QbqX QbqY Qbqa Qbqb Qbqc Qb6E.
  Theorem Yh3m input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys YaN dispatch ->reached YaN dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ (forall a,YlO dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YWP bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@Yeus HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(Yh3l input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(YpP code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yh3h input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd8E input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(Yest post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qbqd.
Module Qbqe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3n QacS Qavw Qacp Qdw QaD Qcx Qas Qe2 QdO Qld QeB Qkv QTm QcC Qbm QbO Qa0 Qc2 QbE Qat Qa9 QcH Qau Qae QaL Q0d QjR QaS Qag Qb5 Qab QU QZ QN QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qavx Qb5E Qb5F Qb5I Qb5J Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E.
  Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeEw)(functions guestAst) &&keeps_key k YeEw delegated_warm) [strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh3n {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory ceiling: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd75 s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd74 s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YIQ(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YD b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd7O s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEv s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya6 s bs pl rows n bo arr tx log builder)by(exact(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yeq s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Yrs s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yo r<>tab).
{ destruct(Ybv _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yo selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yo pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yo(old++fresh)++map Yo pre) (map Yo post)(Yo selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(YeAI s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Yon s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads)b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yh1 _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads)item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix)hp old fresh Hp Bo Tx Group)as(sitem&SIndex&SWidth&SOrder&SReady&SApart&SScratch&SSeparated).
assert(SIndexName:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:YaB t top sitem).
{ pose proof SReady as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp top _ _ _(table_lanes sitem)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yh1 _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YqC s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(Yesc s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold Yn in H';unfold Yn in Top;rewrite Top in H';injection H' as<-;destruct(Yrs t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
*exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
*exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yesn s t hp top directory segments segments records zones ceiling item sitem Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End Qbqe.
Module Qbqf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavu Qcx Qas QaL Qm6 Qap QMR Q0d QacU QacK Qb3 Ql4 QyU Qbe Qab QJ QT Qdw QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E.
  Definition Yh3o {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yyd s Yf1 gate/\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\ YaV gate bs tx msg fence first owns/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\ ((raised=false/\Yd7S gate ended gate false rv/\ Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached Yf1 gate YlD copied/\ evaluate(YlD,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaV copied bs tx msg fence first(Yai owns key stop) /\ Ya6 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan copied msg 152 first/\YdH copied child msg/\Yd7S gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ Ypw warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End Qbqf.
Module Qbqg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QacV Q6W QyU QaD Qas Qdw Qae Qac QQ QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E Qbqf.
  Theorem Yh3p {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh3o s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaV(Yj t)bs tx msg fence first owns).
rewrite Exit;exact(Yd7X gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yn last h)by(unfold Yn;rewrite Globals;exact Ptr).
pose proof(proj2(Yet6 copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(Yest last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qbqg.
Module Qbqh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavq QawQ QJN Qr5 Qavp Qby QawP Qavn QdO Qcx Qaz QaB Qac QawO QbO Qc2 Qas QN QT QJ QQ QeO QaT Qab QU Qau QiP QhA.
Import lemmas.
Import QaB Qax.
Import Parameters.
Import alignment.
Import QaX Qau Qbg Qak Q7M Qbf Qaj Qac Qeu QcZ QbX QQJ Qbe QaYg Qac6 Qio Qac7 Qcx Qaz QD1 QawR QawQ QawP QJN Qc2 QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Theorem Yh3q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,YdP(YbE bs pl rows n log bo arr builder tx)tx base bytes ->YD base bytes a -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qbqh.
Module Qbqi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qdw Qas Qap Qau QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E.
  Import Parameters.
Import Qau Qap QNQ Qaa.
  Lemma Yh3r {F}(s:state 64 F)bs tx msg fence first owns child a off:YaV s bs tx msg fence first owns ->YH child ->YD tx 72 a ->off<=280 ->a<>(child+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(Lo&Hi&_)(In1&In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof YeTk;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbqi.
Module Qbqj.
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
Import Qavt QvB Qas Qdw QJ QN QT Qab Qaw0 Qb5J Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qb6E Qbqd.
Import words.
Import Qaw0 Qaw1 Qavu Qdw Qas Qab QN QT QJ Qaw2 Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qbqd Qb6E Qbqh Qau Qap QNQ Qaa Qad QvB Qb5J.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Lemma Yh3s {F}(s:state 64 F)bs tx msg fence first owns a off:YaV s bs tx msg fence first owns ->YD tx 72 a ->off<=176 ->w2n a<scratchStart/\a<>(msg+n2w off)%w.
Proof.
intros(hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_)(In1&In2)Off.
pose proof YeTk;pose proof(w2n_lt(Yy:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
Qed.
Lemma Yh3t {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segs&recs&zns&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End Qbqj.
Module Qbqk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QH4 Qdg QaG Qai Qap ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QnJ Qaa Qdw Qaw7 Q9p QMR QacV QacU QyU Ql4 Qavu QZ Qae.
Lemma Yh3u {F}(s t:state 64 F)msg: (forall i:N,152<=i<=160 ->Yl t msg i=Yl s msg i) ->YbF s msg ->YbF t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(Yl t msg 152)) /\w2n(theWord(Yl t msg 152))+88<=w2n(theWord(Yl t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.
Lemma Yh3v {F}(s t:state 64 F)rv bs tx msg fence first owns:mapped s ->Ya s(strlit "msg")msg ->YaV s bs tx msg fence first owns ->evaluate(Yyd,s)=(YdZ true rv,t) ->YbF s msg ->YbF t msg.
Proof.
intros M Msg Group Run Order.
destruct(Yd6w _ s s t msg rv(proj1 M)(reached_root Yd2t s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs tx msg fence first owns).
{ change(YaV(Yj gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(YJM gate ended true rv bs tx msg fence first owns Mg Gate Eval)as[(Bad&_)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
change(YbF(Yj t)msg);rewrite Exit,End.
refine(Yh3u gate last msg _ _).
- intros i R;unfold Yl;rewrite Memory;apply Keep;left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- change(YbF(Yj gate)msg);now rewrite Frame.
Qed.
Lemma Yh3w {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->YaV h bs tx msg fence first owns ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->YbF h msg ->YbF t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(YeFC start h t lower child msg rv[]eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_&Words).
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
change(w2n hp<=scratchStart)in Hi.
apply Yh3u;intros i R;unfold Yl;apply Words.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbqk.
Module Qbql.
Import Qbqk QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcx Qas QDF Q7f Qig Ql4 QoG Qap QaL Qbr Qb9 Qan Qaz QZ Qab Qai QaU Qah QU QN QT QJ QQ QG Qac QY QaD Q2i Qavt Qacp Qaa QpM Qm6 Qln QFM Qcu Qag Qdw Qba Qbb QcH Qau QbE.
Open Scope N_scope.
Import Qb5h Qb5M Qau.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavu Qb5J Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E Qbqd.
    Theorem Yh3x input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ raised rv,t) ->lower<=clock t ->exists post last YK7,reached YaN s Yyd post/\ evaluate(Yyd,post)=(YdZ raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan post msg 152 first/\YdH post child msg/\ YaV post bs tx msg fence first owns/\ (YbF s msg ->YbF post msg) /\ (forall a,YD tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ raised rv,end_))in R.
destruct(YGW raised YaN s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcI ptr 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Ypw ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yest s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yh3m input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(Yest ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(TxRecip:forall a,YD tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(Yesr _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(YetW input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt Base Front Lo ltac:(lia)Addr U P Call Cut)as(_&TxK).
intros a In;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YD tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yj ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,YlO s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbH _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:YbF s msg ->YbF post msg).
{ apply Yh3u;intros i RangeI;unfold Yl;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qbql.
Module Qbqm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacT QaD Qdw Qacp Qas Qap QaL Q0d QyU Qae QcH Qau QZ QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S QbqW QbqX Qbqa Qbqe Qb6E.
  Import Parameters.
Import Qbqi Qb5M Qb5O Qb5h Qavw Qa0 QaD QbE Qat QaT Qau Qap QbqW Qbqe Qaix QacQ Q3n.
  Theorem Yh3y {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaV copied bs tx msg fence first owns ->Ypw copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ Ypw warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (forall a,YD tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YpP copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd7P copied last child first key bs tx msg fence first owns(fun s=>Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YD tx 72 a \/journal_header copied tx a ->memory s a=memory copied a)) (fun s=>Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YD tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(Yet6 copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yh3d s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh3r s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh3r s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(Yet5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(Yet5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yh3n s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd75 s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeEv s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybv s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset r)=Word(Yo q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybv s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yl s msg 152=Word(Yo w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yo q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(Yesz _ _(Yo q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qbqm.
Module Qbqn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavu Qcx Qas QaL Qaa Qm6 Qap Qbr Qb5 QMR Q9p Q0d Qaca QacU QacK Qb3 Ql4 QyU Qbe Qab QJ QQ QT Qdw QaD QZ Qae QUd Qbb QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E.
  Import Qbqm Qb5M Qb5h Qau.
  Definition Yh3z {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yyd s Yf1 gate/\(forall a,YD tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\ YaV gate bs tx msg fence first owns/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\ ((raised=false/\Yd7S gate ended gate false rv/\ Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached Yf1 gate YlD copied/\(forall a,YD tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\ evaluate(YlD,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaV copied bs tx msg fence first(Yai owns key stop) /\ Ya6 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan copied msg 152 first/\YdH copied child msg/\Yd7S gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ Ypw warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (forall a,YD tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem Yh40 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->YdH s child msg ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaV s bs tx msg fence first owns ->evaluate(Yyd,s)=(YdZ raised rv,t) ->Yh3z s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yh3z.
change(evaluate(Yd2t,s)=(YdZ raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2t s Yf1 gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6w|eapply YMx]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya6(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Yest s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:YdH gate child msg).
{ change(YdH(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YD tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yj gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YJM gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbH _ _ _ _ At)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yet6 gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YNJ gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YD tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(YetT gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yh3y copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(Ytv hp stop owns Al Room).
Qed.
End Qbqn.
Module Qbqo.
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
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import QhP QbE QhX Qdq Qzz.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import Qhl Qau Qdw Qbi QhP Qat Qa0.
  Theorem Yh41 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall row' tab' x,List.In row' tx_rows ->Yl s tx(record_offset row')=Word tab' ->tab'<>tab ->YD tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Ycy7 s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->Yl s tx(record_offset row')=Word tab' ->tab'<>tab ->YD tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(Ybv s tx tx_rows fresh row' Tx InR)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset row')=Word(Yo q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(Yo q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyX s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(Ycyd pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Ycye(old++fresh)warm _ Same)as(both&warm' &NewList&BothSame&WarmSame).
destruct(Ycye old fresh _ BothSame)as(old' &fresh' &MidList&OldSame&TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Ycyf t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Ycyf t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Ycyf t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
*rewrite<-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qbqo.
Module Qbqp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QF9 Qcx QvB QaD Qdw Qhl Qacp Qat QdY QcC QbE Qc2 QbO Qa0 Qbi Qbm QaT Qas Qaz QZ QU QN QT QJ QQ Qae QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qavb Qbqo Qb5M Qb5L Qhl Qau Qcx Qbi Qa0 Qbm.
  Lemma Yh42 {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:Ya6 s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[YaL]) ->List.In j[16;32;48;64;24;56] ->Yl s bs(record_offset row)=Word a ->Yl s tx j=Word b ->a<>b.
Proof.
intros(hp&old&fresh&_&_&_&_&_&_&_&Bl&Tx&Unique&_)Ir Ij Ga Gb Eq;subst b.
destruct(Ybv s bs _ old row Bl Ir)as(xs&q&ys&Eq1& ((_&Gq) &_)).
destruct(journal_row j Ij)as(r&Itx&Or).
destruct(Ybv s tx tx_rows fresh r Tx Itx)as(xs' &q' &ys' &Eq2& ((_&Gq') &_)).
change(Yl s bs(record_offset row)=Word(Yo q))in Gq.
change(Yl s tx(record_offset r)=Word(Yo q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(Yesz _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem Yh43 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) -> (block=false ->List.In(record_offset row)[8;40]) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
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
assert(Updated:YaV t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(Yh41 s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yh42 s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(Yh41 s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1&W1&P1).
split;[exact T1|split;[exact W1|]].
intros a(j&tb&Ij&Gj&Ca);destruct(journal_row j Ij)as(r' &Ir&Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yesx s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables&Words&Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(YeE9 s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run)).
Qed.
End Qbqp.
Module Qbqq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qavb Qas QaD Qat QeO Qrz QbE Qa0 QaT Qbm Qaz QZ QU Qab QN QT QJ QQ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLG QawN Qbqp Qb5M.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
  Theorem Yh44 ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yh43 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yo item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun _=>or_introl eq_refl)Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yj ent)tx a);rewrite En;exact Ha).
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem Yh45 ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yh43 ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaL(Yo item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun E=>False_ind _(Bool.diff_true_false E))Body)as(Warm&Final&Words&Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yj ent)tx a);rewrite En;exact Ha).
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qbqq.
Module Qbqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QLG QaD Qas Qaz Qc7 Qab QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qavn QawN Qau Qbqq Qb5M Qb5h QawO.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
  Theorem Yh46 ceiling(s t:state 64 F)addr rv:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\forall a,YD tx 72 a \/journal_header en tx a ->memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp&old&fresh&warm&_&_&Lim&_&TF&FM&MF&FH&_) &_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,YD tx 72 a \/journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)by(intros u a Pu Ha;exact(YetV u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\ P u)_ _ _ s t addr rv M(conj Cat(fun _ _=>eq_refl))Q Addr _ Run).
- intros u v Frame[Cu Pu];split;[exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(Yj v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu[Cu Pu]Query Key Mark.
destruct(Yh44 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu[Cu Pu]Query Key Mark.
destruct(Yh45 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep&Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here[Cu Pu]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End Qbqr.
Module Qbqs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavq Qba Qig QawQ QJN Qr5 Qu4 Qavp QxE Qu2 Qfv Qaw QDS Qby QbC Qic QawP QLG Qavn Qavo QaD Qacp QZi QdO Qcx Qaz QyJ Qb9 Qah Qan Qai QaB Qac QY QawO QawH QaI Qas QN QT QJ QG QQ QeO QaT Qae Qab QU Qau Qaa QZ QiP QhA.
Import lemmas.
Import QaB Qax.
Import Parameters.
Import alignment.
Import QaX Qbg Qak Q7M Qbf Qaj Qac Qeu QcZ QbX Qic QQJ Qbe QaYg Qac6 Qcx Qaz QD1 Qbqh Qbqr Qb5c Qio Qaa Qau Qb5b Qb5h Qb5M Qb5N Qae QawR QawQ QawP QJN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Theorem Yh47 input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yh46 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(Yas _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(YetL input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(YetU input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(Yd7H input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEm input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yh48 input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\forall a,YD tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(Yh47 input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\(forall a,YD tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t/\forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(Yj t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YpP b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(YetT b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group(YetV b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1&H1&_&Hi1).
unfold Qae.Yn in Ptr,H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
split.
- exact(YJ2 b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDw b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yh49 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(YetM u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep&Hd).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j&tb&Ij&Gj&Ca).
destruct(Yet3 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1&_&Lo1&Hi1&Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold YU in Sep.
pose proof G as(hg&og&fg&Hg&_&_&_&TxG&_).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:Yl u tx j=Word tb).
{ unfold Yl in*;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hg);lia);unfold buf in*;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in*;destruct Ca,Sep;[right|left];lia.
Qed.
Theorem Yh4A input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys YaN dispatch ->reached YaN dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YD tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\forall a,YD tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh48 input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(YpP code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo3 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yj t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh3q code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh49 code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(YetV code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qbqs.
Module Qbqt.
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
Import Qavt QLG QacP Qaca QF0 Q0d QaD Qb3 Qas Qaz Qig Qba Qb9 Qah QaU QJ Qac QN QT QU QQ QG QY Qab Qai Qan Qaw0 Qb5Q Qb5R Qb5S Qb6F QbqQ QbqX Qbqa Qb6E Qbqd.
Import words.
Import Qaw0 Qaw1 Qavu QacP Q0d Qig QaD Qb3 Qas Qba Qaz Qb9 Qah Qan Qai QaU Qab Qac QN QT QJ QQ QG QY QU Qaw2 Qb5Q Qb5R Qb5S Qb6F QbqQ QbqX Qbqa Qbqd Qb6E Qbqj Qbqs Qb5M Qbqh Qau Qap QLG.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yh4B input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\ evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\ (forall a,YD tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(Ytv key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(Yeus bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(Yh3m input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YD tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh4A input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yh3t _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(Yeus bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qbqt.
Module Qbqu.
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
Import Qavt QaD Qb3 Qas Qdw Qaz Qig Qba Qb9 Qah QaU QJ Qac QN QT QQ QG QY Qab Qai Qan Qaw0 Qb5J Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qb6E Qbqd.
Import words.
Import Qaw0 Qaw1 Qavu Q2D Qch Qbr Qig QaD Qdw Qb3 Qas Qba Qaz Qb9 Qah Qaw QZ Qan Qai QaU Qab Qac QN QT QJ QQ QG QY Qaw2 Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qbqd Qb6E Qbqt Qbqn Qb5i Qb5O Qbqj Qbqs Qbqh Qap Qbqi Qb5J Qacr QacX Q6W.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yh4C input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yyd post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaN,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yh3z post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaV ended bs tx msg fence first base/\ Ypw ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YMJ post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaN dispatch Ygq s ->YaV s bs tx msg fence first base ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),last) ->YaV ended bs tx msg fence first base/\ Ypw ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YMJ s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yh3f dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaV(Yj ended)bs tx msg fence first base);now rewrite Frame.
- exact(Yest last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(Yj ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh3s s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh3s s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(Yet4 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YVG start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YMK post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yh4B input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yh3e dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YMJ done_ tail tx).
{ intros a H0.
pose proof(YC8 done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh3s done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(Yet4 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh3r done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(Yet5 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YC8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(Yest tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YMK post gate ended tx Fit TxGate(YMK gate copied ended tx Fit TxCopied(YMK copied warmed ended tx Fit TxWarm(YMK warmed done_ ended tx Fit TxDone(YMK done_ tail ended tx Fit TxTail(YMK tail end_arm ended tx Fit(YetX tail end_arm tx Frame)K1)))))).
Qed.
End Qbqu.
Module Qbqv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import QacV QyU QaD Qas Qdw Qae QG Qac QQ QN QT QJ Qab Qb5J Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E Qb6H QbqV Qbqf.
Import Parameters.
Import Qaw6 Qaw7 QaD Qas Qai QaG Qdg QH4 Qae Qap Qaa Qdw ProtectedGlobal QU QG QQ Qac QN QT QJ Qab.
Import Qb5J Qb6H.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QyU.
Import Qaw1 QaD Qdw Qas Qai Qab Qac QN QT QJ QQ QG QU Qb5Q Qb5R Qb5S QbqX Qbqa Qb6E Qb6H Qbqf Qap Qaa Qb5J Qbqg QbqV Qbqj Qaw7 Qbqn Qb5i Qb5O.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yh4D {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:Yh3z s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->Yh3o s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate&ended&Here&_&Exit&Name&First&Warm&Guard&Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm&key&stop&copied&last&At&_&Tail&End&Addr&Al&Room&Group&Block&Catalog&Slot&Handle&Back&W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed&fin&R&E&Fr&K&T&C&_).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem Yh4E {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Yh3z s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns -> (YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ YMJ s t tx.
Proof.
intros Cover M Copy.
split;[exact(Yh3p s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover M(Yh4D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate&ended&Here&TxGate&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&TxCopied&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YMK s gate t tx Fit TxGate(YMK gate copied t tx Fit TxCopied(YMK copied last t tx Fit(YetY copied last tx Memory)_))).
exact(YetX last t tx(eq_trans Exit End)).
Qed.
Theorem Yh4F {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first rv owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->YaV h bs tx msg fence first owns ->Ypw h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns/\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YMJ h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeFB start h t lower child bs tx msg fence first owns rv M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeFC start h t lower child msg rv Yh3c cleanup_checks_catalog_pair M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros a[In|Ha];[destruct(Yh3s h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo&Ne);exact(Words a Lo Ne)|]].
2:{ destruct(Yet4 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc&Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(Yeux h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbqv.
Module Qbqw.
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
Import Q9v Qas QaH Qab QN QT QJ Qby QbX Qt5.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qb6E.
  Import Qc4 Qbqj Qbqu Qb5i.
  Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->YMJ m x tx.
End Qbqw.
Module Qbqx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qas Qb5 QMq QkI QaX QN QT QJ Qab Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Q9v Qb5Q Qb5R Qb5S.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
  End Qbqx.
Module Qbqy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qas Qb5 QMq QkI QaX QN QT QJ Qab Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Q9v Qb5Q Qb5R Qb5S.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5h Qbqx.
  End Qbqy.
Module Qbqz.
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
Import Qnx Qr5 QFD Qe2 Qcx Qas QaiF QJh QkI Qc4 QAo Qfv Qavd Qave QaY Qan Qb9 QG QN QT QJ Qaf QQ Qac QY Qai QU Qab Qah Qaw Qu4 Qba Qt5 QxH Qazj Qazm Qag Qa6 QZ Qazw Qaz9 Qei Qdq Qa0 QaE QeA Qdr QaL QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import Qavf Qb5I Qb5Q Qb5R Qb5S Qb5X.
  Import Qb5a Qb5g Qb5h Qb5M QyJ Qau Qc4 QhW Qh9.
  Lemma Yh4G {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YYg s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&sg&rc&zn&A&B& (C&_) &E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem Yh4H input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor, (w2n log+YP<=w2n tx/\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ (forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl ready tx(record_offset spec)=Word p/\ YeB ready p/\Yan ready p 24(n2w 0)) /\ FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\ reached body sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YYg ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YetK start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyN,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeEV start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM&oM&fM&HM&_&HighM&_&TxM&_).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed: (Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YYg post bs pl rows n bo arr tx log buf cell directory floor) /\ (memory post target=memory sys target/\forall a,YD tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(YetS bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target/\forall a,YD tx 72 a \/journal_header mid tx a ->memory st a=memory mid a)D Out(reached_trans _ _ _ _ _ _ Site Visit) (active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(YetV x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H)end)) (conj FreshWord(fun a _=>eq_refl))_ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&BsG&_).
split;[exact(eq_trans(YeEW input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite<-(proj2 Seen a0 H0).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(YetU input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia)U P Witness WTime a0(YetV u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(YGE input ctxt s0 k out _ u D Out WOut)as(bs' &nib0&Bs' &Nib0&Nfit).
rewrite BsG in Bs';injection Bs' as<-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YkW u finish a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime). }
destruct Observed as(Done&SeenPost&TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YeZm ent post _(proj1 Mm)Call).
exact(Yea3 sys mid(YN _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YSp true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YPJ start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeWe start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At) (eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YeZl ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbQ))).
rewrite(YeZl ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(YeaF bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group(Yh4G mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia) (YboS mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact JournalName|];split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as<-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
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
End Qbqz.
Module Qbr0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qcx Qas QaD QFb Qb5 Qba Qb9 QSn QMq QQx QRc Qbw QkI Qd7 QaX Qbb QUd QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QaL QZ Qahj Qd5 QbN Qaij Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Q9v Qb5J Qb5P Qb5Q Qb5R Qb5S Qb5X.
  Example system_constructor_catalog_globals_keys5:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5h Qb5M Qae Qc4 Qbqx.
  Import Qazh QaE QxH Qdr Qa0 QaT Qazg Qaa Qau Qbqz.
Local Example system_constructor_rollback_globals_h:forallb(fun k=>tail_key_check k 6 YIB Yml) [journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh4I input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first, (exists address,w2n tx+72<=w2n address/\w2n log+YP<=w2n tx/\ FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl wrapper tx 32=Word address/\Yan wrapper address 24(n2w 0) /\ forall off,List.In off[16;24;48;64] ->exists p,Yl wrapper tx off=Word p/\YeB wrapper p) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yaj bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ypw wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yh4H input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor& (LogOrder&Journal&Cap&Headers&Zero) &JournalName&TxReady&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(YetT ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group(YetV ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1&Hp1&_&Hi1).
unfold Qae.Yn in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as<-;exact Hi1. }
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcyA input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbH _ _ _ _ From).
pose proof(QUd.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(Yess ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(Yet6 ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YcyF ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXx _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Ycu4 sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZl start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->exists p,w2n tx+72<=w2n p/\Yl wrapper tx(record_offset spec)=Word p/\YeB wrapper p/\Yan wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p&Pos&Slot&Root&Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YeZf ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_&Limit).
assert(KeepField:forall off,off+8<=88 ->Yl wrapper p off=Yl ready p off).
{ intros off H;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yl in*;rewrite Keep;[exact Slot|pose proof(YMI spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold YeB in*;rewrite KeepField by lia;exact Root|split].
+rewrite Dom;exact(proj1 Count).
+rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
+destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qbr0.
Module Qbr1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbB QBI QyH QnL Qkf Qel QqE Qvl QER Qg6 QaX QaM QgM Qbb Qae Qby Qb5 Qji QaH QZ QUd QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QavW QxH Qag.
Example wrapper_catalog_globals_keys8:forallb(fun k=>forallb(Qag.entry_ok k YdMb)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yh4J {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybk s Ylp post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQp(strlit "out")Yd9 ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDy route last packet msg(YN _ _ C _ _ Visit)Out Arg(YczF route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykq _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YzA s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YN5 s route Yd9 packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YCm key(Reflected key In)s route Yd9 packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbH _ _ _ _ Full).
- exact(QUd.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qbr1.
Module Qbr2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH QbB Qkf Qas Qby Qdw Qb3 Qacp QaD QZ QU Qab Qac Qaa QQ Qaf QJ.
Open Scope N_scope.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S QbqO.
  Import QavX Qau Qaa.
  Import Qbr1 Q6E.
  Theorem Yh4K {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNN s tx log address ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNN en tx log address/\ reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ YaV en bs tx msg fence first(Yai owns packet stop) /\ Ypw en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaV mid bs tx msg fence first(Yai owns packet stop) ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV t bs tx msg fence first(Yai owns packet stop) /\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh4J s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Yet6 s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Ycyh s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZg s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeE1 post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaV post bs tx msg fence first(Yai owns packet stop)).
{ change(YaV(Yj post)bs tx msg fence first(Yai owns packet stop));rewrite Post;exact Mt. }
pose proof(Yest mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh3V post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaV(Yj t)bs tx msg fence first(Yai owns packet stop));rewrite Final;exact Lt.
- exact(Yest last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbr2.
Module Qbr3.
Import QnJ.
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
Import Qau Qdw Qb3 Q9v QaD Qcx Qas Qqs QLa Qof QDF Qba QBu QbU QbB QaH Qgi QcZ Qfv Qbg Qan Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QaL Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavg Qb5J Qb5Q Qb5R Qb5S Qb5X QbqQ.
  Import Qbqx Qc4 Qby Qae.
  Import Qbqy Qb5M.
  Import Qbr0 Qbr2 Q6E.
Theorem Yh4L input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNN process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbF process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ Ypw process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ Ypw returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh4I input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(YewK input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh4K wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yest call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(Y92 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yn in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yn in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YEs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(Ysb wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qbr3.
Module Qbr4.
Import QacN QaD QacM Qbv Qrr Qlr Qaw QzZ Qfv Qji Qm6 Qby Qad Qaa Qae QPY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QfX QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ Qcx QMq Qa4 Qac Qavj.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
  Definition Y8c:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].
Example opening_catalog_names_kept_jstor:forallb opening_group_key Y8c=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh4M input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ lower<=clock last/\Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key Y8c ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->YdH after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykq _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y3K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
destruct(YRZ input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YY6 e mid _ Body)as Spent.
pose proof(Y8d start e(lower+1)M(Yaa _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YIz e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(YbqZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycq s root_open b)in Steps.
assert(Keys:forall key,List.In key Y8c ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbU key _(YbM key 10)Yf3 Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YKc _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma Yh4N input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\Ya6 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key Y8c ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Ydg s bs pl rows n bo arr tx log builder msg fence first ->YdH after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(Yh4M input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:YhR after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yl;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y92 s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd7F s bs tx msg fence first _ Warm)]].
Qed.
End Qbr4.
Module Qbr5.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6W Qdw Qacp Qcx Qas QaL Qaa QaD Qby Qm6 Qgk Qez Qof QfF QaH QDF Qb5 Qai Qab QU QZ Qah QN QT QJ QQ QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5J Qb5Q Qb5R Qb5S Qb6D QbqX Qbqa Qb6E.
  Import Qbr4 Q6E.
  Theorem Yh4O input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YNN s tx log address ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YNN after tx log address/\ reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ Ypw after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YC8 s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yh4N input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YRW s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y4C s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Keys;cbn;tauto).
pose proof(Yeuq s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yl after msg i=Yl s msg i).
{ intros i Offset;unfold Yl;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:YNN after tx log address).
{ apply(YeZg s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem Yh4P input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->Ypw s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YNN s tx log address ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,YNN after tx log address/\ reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ Ypw after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(Yh4O input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after&last&Kept&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qbr5.
Module Q2M.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QFz Qdw Qb5 QaD Qas QaG Qby Qae QfF QaH QUd Qab Qbb QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb5J Qb6H QeA Qag QG Qb9 QJ.
  Theorem Yh4Q {F}(after finish final:state 64 F)child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YD1 false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaV finish bs tx msg fence first owns ->Ypw finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish/\globals launch=globals finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbH _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QUd.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(Yeuw finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names) (f_equal(fun g=>FLOOKUP g(Yag false))Names) (f_equal(fun g=>FLOOKUP g(Yag true))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.
Lemma YM3 {F}(start out x y:state 64 F)p q:code start=Yi ->reached QG.entry_call start Yaq out ->reached Yaq out p x ->reached Yaq out q y ->FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(YN _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split.
- rewrite(proj2(Yaf _ _ CJ Yaq out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yaf _ _ CJ Yaq out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
- rewrite(proj2(Yaf _ _ CC Yaq out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yaf _ _ CC Yaq out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
Qed.
End Q2M.
Module Qbr6.
Import Qbqk QnJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavu Qcx Qas QDF Qgk QfF Qig Ql4 QFz Qad0 Qacz Qaiv QZ Qbr Qch QbU QbB QaH Qba Qb9 Qai QaB Qab QaU Qah QU QN QT QJ QQ QG Qac QY Qaw2 QaG Qaw Qbb QUd QaD Qdw Qb3 Q6W QaL Qm6 QBU Qln QpM Qaa Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import Qdw Qb3 Q9v QaD Qcx Qas Qof QDF Qba QbU QbB QaH Qan Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QaL Qt5.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc Qb5J Qb5Q Qb5R Qb5S Qb5X QbqP QbqQ QbqX Qbqa Qbqf Qb6E.
  Import Qc4 Qbqj Qbql Qbqn Qbqu Qbqv Qb5i Qb5M.
  Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->YMJ m x tx.
Import Qbr3 Qbr5 Q2M Q80 Qnx QaB Qbb Q6E Qb9.
Theorem Yh4R input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs -> (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNN process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ fresh_keep_h sys process tx/\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbF process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ Ypw process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNN after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbF after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists mid returned,Yj mid=Yj tailfin/\Yj before=Yj returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\ (YD1 false after after tailfin(ValWord child) /\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\YHc launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YK7, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaN dispatch/\ Ypw dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan dispatch msg 152 first/\ reached YaN dispatch Yyd post/\ evaluate(Yyd,post)=(YdZ raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YD1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\ YdH post child msg/\ YaV post bs tx msg fence first owns/\ Yh3o post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaV finish bs tx msg fence first owns/\ Ypw finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YHc launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaV tailfin bs tx msg fence first owns/\ Ypw tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbF tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qc4.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(YSp true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(YaG Qc4.fresh_tx_call _ _ _ _ eq_refl R0)as(m&Fm&_);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh4P input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0&o0&f0&w0&_&_&_&_&TF0&FM0&_);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG&oG&fG&HG&_&_&_&TxG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
pose proof AFields as(_&_&AZ&AJ&AC&_).
assert(WarmA:YbF after msg).
{ change(w2n msg+176<=w2n(theWord(Yl after msg 152)) /\w2n(theWord(Yl after msg 152))+88<=w2n(theWord(Yl after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(Yh3W after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(Yh4Q after after tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory&LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:Yetg launch log).
{ destruct(YM3 start out launch after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yetg;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:YHc launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yeth m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbH _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgY dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(YvO start after depth dispatch lower child _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yuu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(Yh3x input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YK7&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost&KeepOrder&TxRecip).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(YMK m after post tx Fit(TxAfter m Fm)(YMK after dispatch post tx Fit(YetY after dispatch tx _)TxRecip)).
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh40 post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaV finish bs tx msg fence first owns/\ Ypw finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YHc launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(Yh4C input ctxt s0 k out sys dispatch ended post end_ lower val child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final&TxEnded).
assert(TablesFinish:YaV finish bs tx msg fence first owns).
{ change(YaV(Yj finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(Yest ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yj finish));rewrite End;exact(YI _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yj finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbH _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yj finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QUd.reached_byte_order _ _ _ _ Dispatch). }
destruct(Yh4Q after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory&LNames).
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YC8 dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yan dispatch child 112 msg).
{ split;[exact(Ycr dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd8b input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yl dispatch msg 104=Yl after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yl in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
assert(LJ:Yetg launch log).
{ destruct(YM3 start out launch after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ After AtLaunch)After)as(EJ&EC).
unfold Yetg;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YMK m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:YHc launch tx log address).
{ destruct FreshRun as(m0&Fm0).
exact(Yeth m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbH _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YMK m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yl dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Yda5 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaV tailfin bs tx msg fence first owns/\ Ypw tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbF tailfin msg/\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(Yh4E post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Copy)as((Tables&Bound) &TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaV handler bs tx msg fence first owns).
{ change(YaV(Yj handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(Yest end_ handler bs pl rows n bo arr tx log buf cell directory floor _ FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yj handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaP _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(Yh4F start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog&TxH).
split.
- change(YaV(Yj tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(Yest done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:YbF dispatch msg).
{ apply(Yh3u after dispatch msg);[|exact WarmA].
intros i _;unfold Yl;rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yh3v post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue(KeepOrder OrderD))as OrderE.
assert(OrderH:YbF handler msg).
{ change(YbF(Yj handler)msg);now rewrite FromCode. }
change(YbF(Yj tailfin)msg);rewrite EndTail.
exact(Yh3w start handler done_ lower child msg(ValWord child)bs tx fence first owns M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup Handler OrderH). }
intros m Fm;exact(YMK m post tailfin tx Fit(TxPost m Fm)(YMK post end_ tailfin tx Fit TxE(YMK end_ handler tailfin tx Fit(YetX end_ handler tx FromCode)(YMK handler done_ tailfin tx Fit TxH(YetX done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,YK7;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(Yh4D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qbr6.
Module Qbr7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qava QaX QaH QbB Qkf Qas Qby Qdw Qb3 Qacp QaD QZ QU Qab Qac Qaa QQ Qaf QJ.
Open Scope N_scope.
Import Qb5J Qb5P Qb5Q Qb5R Qb5S QbqO.
  Import QavX Qau Qaa.
  Import Qbr1 Q6E.
  Import panProps.
Import finite_map.
Import Qava QMz Qa4 QnL.
  Theorem Yh4S {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YNN s tx log address ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,YNN en tx log address/\ reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaV en bs tx msg fence first(Yai owns packet stop) /\ Ypw en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaV mid bs tx msg fence first(Yai owns packet stop) ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV t bs tx msg fence first(Yai owns packet stop) /\ Ypw t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory t a=memory mid a) /\ memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(Yh4J s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Yet6 s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(Ycyh s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YeZg s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeE1 post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yj t)=memaddrs(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yj t)=be(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbU k _(YbM k 5)Ylp(Check k K)post last _(YN _ _(proj1 M)_ _ ResultAt)Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo&Hi).
pose proof Tables as(h0&os0&fs0&ws0&H0&_&_&_&TxF&FM&MF&_).
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeE1 post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaV post bs tx msg fence first(Yai owns packet stop)).
{ change(YaV(Yj post)bs tx msg fence first(Yai owns packet stop));rewrite Post;exact Mt. }
pose proof(Yest mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yh3V post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaV(Yj t)bs tx msg fence first(Yai owns packet stop));rewrite Final;exact Lt.
- exact(Yest last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qbr7.
Module Qbr8.
Import QnJ.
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
Import Qau Qdw Qb3 Q9v QaD Qcx Qas Qqs QLa Qof QDF Qba QBu QbU QbB QaH Qgi QcZ Qfv Qbg Qan Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QaL Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavg Qb5J Qb5Q Qb5R Qb5S Qb5X QbqQ.
  Import Qbqx Qc4 Qby Qae.
  Import Qbqy Qb5M.
  Import Qbr0 Q6E Qbr3 Qbr7.
Import finite_map.
Import QMz.
  Theorem Yh4T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first, (exists address,YNN process tx log address) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\ (forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ YbF process msg/\Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ Ypw process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ Ypw returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory returned a=memory mid a) /\ memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh4I input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(YewK input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh4S wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yest call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish&TxKeep&KeepAll).
pose proof(Y92 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->forall a,YD tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0&old0&fresh0&Ptr0&_&_&_&TxFit0&_).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qae.Yn in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW&oW&fW&wW&HW&_&_&_&_&_&MF&FH&_).
assert(hW=packet)by(unfold Qae.Yn in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YEs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(Ysb wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qbr8.
Module Qbr9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qas Qgk QfF QbU QaH Qb9 Qai Qab QU QN QT QJ QG Qaw2 QaD Qdw Qb3 QpM Qt5.
Open Scope N_scope.
Import Qbqw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc Qawd Qb5J Qb5Q Qb5R Qb5S Qb5X QbqQ QbqX Qbqa Qb6E.
  Import Qau.
  Import Qbr6 Qbr3.
Import Qbr8.
Import finite_map.
Import QMz.
  Theorem Yh4U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child before packet,reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaV mid bs tx msg fence first owns ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ Ypw returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory returned a=memory mid a) /\ memaddrs returned=memaddrs mid/\be returned=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(Yh4R input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh4T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&_&Dom&Byte&Keep&KeysR) &Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(Yj before)=memaddrs(Yj tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(Yj before)=be(Yj tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(Yj before)a0=memory(Yj tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qbr9.
Module Q4c.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaH QG.
Import asm.
Import QbX QiB QaM QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbX QiB QaM QbN Qav Qdy QaX Qbs.
  Import QKL QbU QG2.
  Example inc_closed:forallb(YaD YGU sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],Seq a b=>YGU p&&excludes_site YGU sys_allowed a&&excludes_site YGU sys_allowed b|seq_first::r,Seq a b=>negb(YGU p) &&excludes_site YGU sys_allowed b&&inc_check r a|seq_second::r,Seq a b=>negb(YGU p) &&excludes_site YGU sys_allowed a&&inc_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YGU p) &&inc_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YGU p) &&sys_allowed f&&inc_check r b|_,_=>false end.
Definition Yh4V:=spine_route YGU(Yh guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check Yh4V(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct Yh4V(Yh guestFn_process_unchecked_system_transaction)=true/\YGU Yec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh4W {F} ds:forall p(s w:state 64 F)q,inc_check ds p=true ->code s=Yi ->reached p s q w ->YGU q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfE _ _ _ _ C Step)as Ct.
inversion Step;subst;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaR _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfE _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaR _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaR _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem YCf {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec w1 ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk&Dst&Mk).
exact(Yede _ _ _ _ _ _ C Dst(Yh4W _ _ _ _ _ Chk C R1 Mk)(Yh4W _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Q4c.
Module QbrA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qas Qgk QfF QbU QaH Qab QU QN QT QJ QY Qaw2 QpM Qt5.
Open Scope N_scope.
Import Qbqw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc Qawd Qb5Q Qb5R Qb5S QbqQ QbqX Qbqa Qb6E.
    Import Qbr6 Qbr3.
Import Qbr8.
Import Q4c QYM QboR.
Import finite_map.
Import QMz.
  Theorem Yh4X {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):code sys=Yi ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached body sys Yec before ->Ya before(strlit "out")packet ->reached body sys YaA after2 ->evaluate(YaA,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->reached body sys Yec before2 ->Ya before2(strlit "out")packet2 ->memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 -> (forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(YQe sys after2 after Code(reached_trans _ _ _ _ _ _ A2(YrU after2))(reached_trans _ _ _ _ _ _ A(YrU after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(YCf sys before2 before Code B2 B);subst before2.
unfold Ya in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End QbrA.
Module QNk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QqW Qzj Q3C Qb5 Qas QeX Qb3 QbpG Qya QB5 Qlq QaR Qau Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition Yh4Y {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall p k,YdL msg item p k -> (forall b len,YuN s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b len,YV ix b len ->YU b len p k) /\ Y7 s bs tx msg fence first(YdL msg item) /\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>YlV X s dir packet h ps rs zs/\ forall p k,YdL msg item p k ->YcP ps rs zs p k).
Lemma Yh4Z {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YhF s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> ((exists p k,YdL msg item p k) ->Yh4Y s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->Yh26 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(Yh2C s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End QNk.
Module QbrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqW Qzj Qb5 QzS QU QQ QJ QN Qau Qat QG QlC Qae Qa9 Qad Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yh4a {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf ->YhF s ws bs pl msg X item ->YbY s hp ws item ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,YV ix b len ->w2n bs<=w2n b/\ YU buf 64 b len) ->Yau(YV ix)item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->YhF t ws bs pl msg X item/\ (forall top,Yn t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdL msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(Yh1 s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YU b n buf 64).
{ intros b n[(-> & ->)|(_&A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:Yz7 s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YCx _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeML hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeMQ initial(YhT true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yn in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:YhF s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh29 s t ws bs pl msg Z item L D Byte Keep Early Dz)as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End QbrB.
Module QbrC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbpW Qbpj QqW Qzj Qau Qae Qaya Qcr.
Open Scope N_scope.
Lemma Yh4b {F}(s t:state 64 F)ws bs pl msg X item h top:88<=w2n pl ->w2n ws+40<=w2n bs ->Yn s h ->Yn t top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YhF s ws bs pl msg X item ->YbY s h ws item ->scan_words s t bs msg item ->YhF t ws bs pl msg X item/\YbY t top ws item.
Proof.
intros L End Ptr Now G Data Cache(Dom&Byte&Early&Words&Grow).
pose proof Data as(PW&_&_&_&_&_&Loc&High).
split.
- refine(Yxv t ws bs pl msg(YdL msg item)X item _(fun b len J _=>High b len J)).
refine(Yh29 s t ws bs pl msg _ item L Dom Byte _ Early(Yxv s ws bs pl msg X(YdL msg item)item Data(fun b len J _=>J))).
intros b len a(J&A);exact(Words b len a J A).
- refine(YeMn s t h top ws item Cache(Grow h top Ptr Now)Dom Byte G _).
intros b len a[(-> & ->)|J]C.
+unfold YD in C;apply Early;lia.
+destruct(Loc b len J)as[(P&E)|A].
*unfold YD in C;apply Early;lia.
*exact(Words b len a J A C).
Qed.
End QbrC.
Module QbrD.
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
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb5 Qas Qci QT Qag Qaw Qan Qah QhB QQ Qc1 Qac Qai Q6S Qaq QJ Qab Qcw QY Qat QG Qb9y Qae Qad.
Open Scope N_scope.
Import QbOX QbR QayR QboV QqW Qb7s Qa9 Qcr.
Theorem Yh4c input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->(forall b len,YV st b len ->w2n bs<=w2n b) ->Ya1 start ws ->YbY s hp ws item ->YhF s ws bs pl msg X item ->Yau(YV st)item ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) /\ YaB t top st/\Yau(YV st)next/\ YbY t top ws next/\YhF t ws bs pl msg(Ygb s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready(PW&Placed&_&_&_&_&Loc&High)Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ygzx input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)as(Pt&h&next&Hp&New&Locations&Carry&Updated).
unfold Yn in Hp;rewrite P in Hp;injection Hp as<-.
destruct Live as(BaseSt&W&Wide&Live).
pose proof(Yh1 s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yao _ _(proj1 storage_index_global_closed)(Ycy,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(YEZ input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L&E).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower(YV st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_&Slot&Width&Older&R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End QbrD.
Module QbrE.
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
Import QqW Qbpj QbrB QbrC QbrD QbpV QbpY QbpW Qev QT Qag Qb7s QU Qaw Qan Qah Qboq QnM QQ Qac Qai Q6S QJ QaU QbR Qab QY QN Qau Qat QG Qo3 Qaya QayT Qae QdZ Qcr.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yh4d input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynr en tx addr ->Yh1b en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YhF en ws bs pl msg X item ->Yn en hp ->YbY en hp ws item ->w2n ws+40<=w2n bs ->Ya1 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->exists next,YhF t ws bs pl msg(Ygb en t X)next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yaa _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
refine(Yh2H en t ws bs pl msg X item addr buf rv Me L ltac:(lia)BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs msg item ->YhF z ws bs pl msg X item/\YbY z h ws item).
{ intros p z h Site H Words.
refine(Yh4b en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh1l en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];destruct R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh4a start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
exists item;exact(Yxv last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yh4c input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live h H) (fun b len J=>proj1(Floor b len J))Work CacheB DataB Gap Mark ltac:(lia))as(top&next&P&Al' &Grow&Name' &Live' &Gap' &WC&DM).
assert(Pu:Yn u top)by(change(Yn(Yj u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh4a start u last top buf rv bs msg st ws pl(Ygb before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YQ0 mid u ws bs pl msg _ next L Exit DM)(Yyt mid u top ws next Exit WC)Name' Size(QayT.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
exists next;refine(Yxv last ws bs pl msg _ _ next Final _).
intros b len _[J|(J&Wide&From&To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yn(Yj last)q);rewrite<-E;exact Q.
Qed.
End QbrE.
Module QbrF.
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
Import QqW QbrE QbpM Q3C Qas QT QbpE QJ QcF QN QcC Qcr.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Lemma Yh4e {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->YhF en ws bs pl msg X item ->Yh26 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yh1M en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Live) &_) (w&r&Geometry).
assert(Ready:exists top,YbY en top w r).
{ destruct Geometry as[(_&W)|( (top&_&W) &_)];[exists bs|exists top];exact W. }
destruct Ready as(top&N& (_&SlotR) &_&_&R).
rewrite Name in N;injection N as<-.
assert(item=r).
{ apply(Yba en h top item r(YaQ _ _ _ Live)(YaQ _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End QbrF.
Module QSi.
Import list.
Import pan_commonProps.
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
Import QaD Qb5 QZ Qbi QWs Q0l Qau Qat QbpC QaT Qae QcC QH0.
Open Scope N_scope.
Import QF5 Qya QvS QlC Qab Qaa QMP QnJ QRV.
Lemma Yh4f {F}(s t:state 64 F)msg:Yj t=Yj s ->YlA s msg ->YlA t msg.
Proof.
intros E H hp ix P N R.
change(Yn(Yj t)hp)in P;change(YaB(Yj t)hp ix)in R.
change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A&M&W).
split;[change(Yh1y(Yj t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(YaU(Yj t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(Yv5 t s hp q(eq_sym E)Q)).
Qed.
Lemma Yh4g {F}(s:state 64 F)msg dir buf:YPR s dir buf ->w2n buf<=w2n msg ->YbF s msg ->YlA s msg.
Proof.
intros Span B(M&K)hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(Yxf s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(Yxf s msg ws Bind M K q J);pose proof(Ymk s hp q b n Q I);lia.
Qed.
Lemma Yh4h {F}(s t:state 64 F)msg:w2n msg+176<=dimword 64 -> (forall a,YD msg 176 a ->memory t a=memory s a) ->forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec).
Proof.
intros Fit W spec[<-|[<-|[]]];unfold Yl;apply W;unfold YD;cbn[record_offset];rewrite Yq by lia;lia.
Qed.
Lemma Yh4i {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Ycf X u v ->Yj9 u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YlA u msg ->YlA v msg.
Proof.
intros Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Eix:ix=st).
{ apply(YIe u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M&W) &_&Whole).
destruct(YBr u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
assert(WordEq:forall a,YD msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b&n&Xb&D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(Yez2 u v msg _ _ _ Warm Bind(Yh4h u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(Yez2 u v msg _ _ _ Warm Bind(Yh4h u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r&I&E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(YIe u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _(Yo r)(ex_intro _ 88(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z&k&Jz&D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End QSi.
Module QbrG.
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
Import Qbl5 QAC Qbl6 QbYR Qbmo Qas QT QdX QaF Qaa Qap QaG QaE QQ Qbc Qac Qct Qaq QJ QaU Qab QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Definition Yh4j main(start:state 64 F)lower ws:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YsE x z ws bs.
Theorem Yh4k main(start t:state 64 F)lower ev rec ws:mapped start ->Ya9 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->Ygst s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->Yh4j main start lower ws ->evaluate(Yz,s)=(None,t) ->YsE s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:Yfq ev rec q).
{ pose proof Fe as(Base&End&_).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia); [cbn in I|];lia. }
refine(proj2(YgPm 255(or_intror(or_introl eq_refl))main start s t ev rec q Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x/\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(YgQK h y ev P r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Move(Old&Q);split.
+exact(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia))Q).
- intros site f args x p ls rt v z Name At Here(Old&Q)En Eval Bound;split.
+exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End QbrG.
Module QbrH.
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
Import QcD QmW Qbl5 Qblb Qhe Qb8m Qe5 QbWw QbgI QE5 Qas QT Qan QaF QaG Qzs QaE QoL QQ QaH Qai QJ QY QN QG QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yh4l {F}(s t:state 64 F)bs:=forall ws item,Yay s ws item ->Ycm s ws bs ->Ycm t ws bs.
Theorem Yh4m input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yh4l s t bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders(Loc&Marks&_)Good Keep Layout.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(Ygtp s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call)as Step.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)as(ws&item&items&Placed&Gap0&Common&Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows&PostCache).
destruct Layout as(w&row&_&Work&PW&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj(Keep ws item(proj1 Prefix)Placed) (conj Position(conj PostCache(conj(proj1 Gap0)PostRows)))))).
Qed.
End QbrH.
Module QbrI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbl7 QbrG Qbl5 Qbla QblX Qbl8 QblQ QbrH Qbl9 Qb8m Qe5 QbWw QyT Qdl QE5 QqS Qas QZ QT QeY Qan QaF Qah QaE QQ Qba Qbu Qac Qai QJ QbR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh4n input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->YgC s tx ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) -> (forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->Yh4j s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->Yh4l s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w&row&_&Work&_&_&_&Prefix&_).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws/\w2n ws+40<=w2n bs).
{ destruct Live as(hp&_&_&_&Base&_& (_&Sl) &_&A&_).
destruct Placed as(u&v&_&tab&_&_&_&_&SlotWs&Bound&_).
unfold Yl in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_&_&_&h&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(Yh4k s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws M(proj1 St)Site Fetch Fr Gap(YcS s ev rec St)Roof Time _(Band ws(proj1 Bounds)(proj2 Bounds)Work)Run q ltac:(lia)Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Yfyu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygsy s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygsw input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygsx input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygtd input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygtl input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygto input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbrI.
Module QbrJ.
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
Import QiD Qbl5 QbYq Qbmo Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qbr Qaq QJ QcF QkB QN Qau Qat SiteTracker QbnJ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YoI o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yh4o ws(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->YsE x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yl y msg 152=Word(Yo peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Yba y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yau(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(Ygxe y z ev hp a _ v(n2w 88)(w2n bs+80-88)Mx Act(conj(Ycr y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run ltac:(now change(w2n(n2w 88:word 64))with 88)ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (proj1(YfV _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End QbrJ.
Module QbrK.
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
Import QBo QiD Qbl5 Qzv QFg QE4 Qdl QbZ Qbmo QE5 Qbne Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qaq Qsi QJ QbR Qab Qaj QY QN Qc5 SiteTracker QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4p ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->YsE en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(YgyL ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0))).
Qed.
Theorem Yh4q ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 boot ws ->YsE x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Yh4p ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR Low Top Work).
Qed.
End QbrK.
Module QbrL.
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
Import QiD Qbl5 QAC QbZQ QblS QbXd QbYi QbWw QbiV Qdl Qbmo QE5 Qh0 Qas QZ QT Qag Qcu Qan QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QY QN Qc5 SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4r ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YsE x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)as(w&item&L0&Placed&Gap0&Seed&Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_&_&_&_&hp&old&fresh&warm& (H&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q Low Top.
refine(Y1s input ctxt initial k y z ev hp v q D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex H Max ltac:(lia)_ Call).
refine(Ygtf s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good)ev Ev l data cap Slot Data Size Small Heap)as(Above&_);left;lia.
Qed.
End QbrL.
Module QbrM.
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
Import QiD QbYY QbZU QbZR Qbl3 Qbl5 QAC QbZQ QblR QbYi Qb8m QbWw QbiZ QbiV QbiX Qdl QbZ Qbid Qbmo QE5 QqS Qh0 QeS Qas Qci QZ QT Qag QIv Qcu Qan QaF Qap QfB QaG Qah QaE Qzp QQ Qkl Qba Qbu Qac Qai Qbr Qaq QJ Qab Qey QY Qnc QN Qc5 SiteTracker QG Qc9 Qjf Qae Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh4s {F} ws(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>YoI s u bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Ycb s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->YsE x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)as(w&item&L0&Placed&Gap0&Seed&Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_&_&_&_&ptr&old&fresh&warm& (Now&_&_&BT&TF&FM&MF&FH&_) &_).
intros a Low Top.
refine(Ygsn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run _ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
Theorem Yh4t ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Ysm msg tx s ->YgC s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YsE x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yji u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygte input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(YgoY input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh4s ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QbrM.
Module QbrN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qbl7 QbrG Qbl5 Qbla QblX Qbl8 QblQ QbrH Qbl9 Qb8m QbWw Qdl QE5 QqS Qas QT Qan QaF Qah QaE QQ Qba Qbu Qac Qai QJ QN QG QbrI QbrJ QbnT QbrK QbrL QbrM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yh4u input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->YgC s tx ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yh4l s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(Yh4n s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Yfyu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Yh4o s bs pl rows n bo arr tx log buf msg fence first Before After ws h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(Ygy3 ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(Ygy1 ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(Yh4q ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(Yh4r ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yh4t ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End QbrN.
Module QbrO.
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
Import QaD QZ QT QiN QcF QaJ QN Qat QaT QbE Qa0 Qbi Qab Qbm QcU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Y12(bs tx msg base:word 64)off:Prop:= (base=bs/\off=72) \/ (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)).
Definition Yh4v {F}(s t:state 64 F)bs tx msg:Prop:=forall base off,Y12 bs tx msg base off ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yo r) ->YaT s h r ->YaT t h r.
Lemma Yh4w {F}(s u t:state 64 F)bs tx msg:Yh4v s u bs tx msg ->Yh4v u t bs tx msg ->Yh4v s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E&H);destruct(B b i P)as(D&G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.
Lemma Yh4x {F}(s t:state 64 F)bs tx msg:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yh4v s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold Yl;now rewrite E|].
intros h r _;exact(Yh6 s t h r E D B).
Qed.
Lemma Yh4y {F}(s t:state 64 F)bs tx msg:Yj t=Yj s ->Yh4v s t bs tx msg.
Proof.
intro E;apply Yh4x;[exact(f_equal(@memory _ _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)].
Qed.
Lemma Yh4z {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->Y12 bs tx msg base off ->Yl s base off=Word(Yo r) ->YaT s h r ->List.In r old \/ (List.In r fresh/\exists spec,List.In spec tx_rows/\record_offset spec=off/\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,List.Forall2(YaU s base)specs items ->List.In spec specs ->record_offset spec=off -> (forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(Ybv _ _ _ _ spec Bind Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(Yba s h hp r q(proj1 Tr) (proj1(proj1 G q(Inc q I)))Same). }
destruct P as[(-> & ->)|[(-> &D)|(-> &D)]].
- left;apply(Find _ _ YaL B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows/\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec&I&E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->]; [apply(Find _ _(Build_record_table 152 20 24 4)W)|apply(Find _ _(Build_record_table 160 52 56 4)W)]; [cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End QbrO.
Module QbrP.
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
Import QZ QT Qaa QiN QaJ Qau Qat QaT QbrO Qbe Qfu QbYl QMm Qas Qap Qab Qbh QN Qae Qb9a QbNl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first).
Definition Yh50(s t:state 64 F):=RM t/\Yh4v s t bs tx msg.
Lemma Yh51(s t:state 64 F):RM s ->Yj t=Yj s ->Yh50 s t.
Proof. intros R E;exact(conj(proj1(YfwJ bs pl rows n bo arr tx log builder msg fence first s t R E))(Yh4y s t bs tx msg E)). Qed.
Lemma Yh52(s u t:state 64 F):Yh50 s u ->Yh50 u t ->Yh50 s t.
Proof. intros(_&A)(B&C);exact(conj B(Yh4w s u t bs tx msg A C)). Qed.
Lemma Yh53(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yh50 s t.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)R H D B Keep;split;[exact R|intros base off P].
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yl;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yfc s t h r Tr D B).
pose proof(Yh4z s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold YD in Cell;apply Keep;lia.
Qed.
End Steps.
Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@Yh50 F bs pl rows n bo arr tx log builder msg fence first).
Lemma Yh54(o s t:state 64 F):Yj t=Yj s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Yh52 bs pl rows n bo arr tx log builder msg fence first o s t A(Yh51 bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.
Lemma Yh55(o s t:state 64 F):E o s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H ltac:(unfold Yn;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max) (K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Yh52 bs pl rows n bo arr tx log builder msg fence first o s t A(Yh53 bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.
Lemma Yh56(o s t:state 64 F):YlR s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(Yh55 o s t A D B _ W);intros;now rewrite G.
Qed.
End Steps.
End QbrP.
Module QbrQ.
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
Import QZ QT QiN QaJ QN Qat QaT Qae Qab QcU QbrO QbrP Qb9E Qko.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh57 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yh4v s t bs tx msg ->memaddrs t=memaddrs s ->YMT s bs tx msg ->YMT t bs tx msg.
Proof.
intros(h0&_&_&_&H0&_)R P Dom((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,Y12 bs tx msg base off ->Yl s base off=Word(Yo r) ->YaT s h r ->Yl t base off=Word(Yo r) /\YaT t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh4z t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,Y12 bs tx msg msg off ->YjZ s msg off ->YjZ t msg off).
{ intros off K L stop Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y12;auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(unfold Y12;auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+destruct(Move bs 72 hb b ltac:(unfold Y12;auto 6) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold Y12;auto 6|exact Aa].
- apply Link;[unfold Y12;auto 6|exact Ak].
Qed.
End QbrQ.
Module QbrR.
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
Import QZ QT QiN QaJ QN Qat QaT Qab QbrO QbrP Qb9E QbrQ Qb9G.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Ypz {F}(origin x:state 64 F)bs tx msg:Prop:=YMT x bs tx msg/\ forall off,off=152 \/off=160 ->Yl x msg off=Yl origin msg off.
Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:Yj y=Yj x ->Ypz origin x bs tx msg ->Ypz origin y bs tx msg.
Proof.
intros E(R&K);split;[exact(Yf1z x y bs tx msg E R)|].
intros off I;change(Yl(Yj y)msg off=Yl origin msg off);rewrite E;exact(K off I).
Qed.
Lemma Y8n {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yh4v s t bs tx msg ->memaddrs t=memaddrs s ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros A B P D(R&K);split;[exact(QbrQ.Yh57 s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End QbrR.
Module QbrS.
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
Import QT Qag QU QTf QgH Qcu QaF QbQ Qap QaG QaV QQ Qbc Qay Qct QJ QgY Qab QtD Qgz QaJ QN QJ8 QbFv Qao QfP QbrR QbrP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma Yh58 {F} (op:N) (Kind:List.In op YfZl)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ya9 a ev rec ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=fun y=>(Yak y bs pl rows n bo arr tx log builder msg fence first/\Ypz a y bs tx msg) /\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r -> (Yak y bs pl rows n bo arr tx log builder msg fence first/\Ypz a y bs tx msg)) ->evaluate(Yz,a)=(None,out) ->Ypz a out bs tx msg/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ exact(conj(Ycu x y bs pl rows n bo arr tx log builder msg fence first SF(proj1 I)) (pinned_frame a x y bs tx msg SF(proj2 I))). }
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj a ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- destruct(Yh55 bs pl rows n bo arr tx log builder msg fence first z z u(Yh51 bs pl rows n bo arr tx log builder msg fence first z z(proj1 Qz)eq_refl)D B ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)ltac:(intros p H0;apply Words;lia))as(Ru&Peers).
exact(conj Ru(Y8n a z u bs pl rows n bo arr tx log builder msg fence first(proj1 Qz)Ru Peers D(proj2 Qz))).
- destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj(proj2 I)(conj E C)).
Qed.
End QbrS.
Module QbrT.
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
Import QbNn Qbl5 QAC Qbl6 QA1 Qup Qb5 Qas QT Qag QU QTf QgH Qh6 Qcu QaF QbQ Qap QaG QaE QaV QQ Qbc Qac Qay Qct Qaq QJ QaU Qab QtD Qgz QN QJ8 QbFv SiteTracker Qao.
Import QbrR QbrP QbrS QaJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YoI s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(F:=F)).
Local Abbreviation Both:=(fun x=>Inv x/\Step x).
Definition Yh59 main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->Both x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z/\Yr0 x z bs tx msg.
Theorem Yh5A main(start t:state 64 F)lower ev rec:mapped start ->Ya9 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Yh59 main start lower -> (forall x,Step x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->Inv s ->evaluate(Yz,s)=(None,t) ->Inv t/\Yr0 s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,y) ->Yah r ->Both y/\Yr0 s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgQK h y ev(fun u=>Both u/\Yr0 s u bs tx msg)r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z Mx Move((Gx&Old) &Re);split.
2:{ refine(YBX s x z bs tx msg Re _).
pose proof(Yh56 bs pl rows n bo arr tx log builder msg fence first x x z Move(Yh51 bs pl rows n bo arr tx log builder msg fence first x x(Tables x Old)eq_refl))as(Rz&Peers).
intros Rx;exact(Y8n x x z bs pl rows n bo arr tx log builder msg fence first(Tables x Old)Rz Peers(proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+exact(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+exact(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here(Px&Re)En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz&Ext).
exact(conj Pz(YBX s x z bs tx msg Re Ext)).
- split;[|exact(YAX s h bs tx msg Eq)].
split;[exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfZl)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(Yh58 op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_&Old) &Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj s ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao(Yag true)allow _(YnY,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+intros q Bound;apply Words;lia.
Qed.
End Layout.
End QbrT.
Module QbrU.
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
Import QkZ QaB QiD QA1 Qup QbOD QbIM Qas QZ QT QU QCk Qco Qaa Qap QaG QQ Qbu Qbr Qab Qbv Qbj QkB QN Qat Qc9 Qjf Qae QcU Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma Yh5B {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(Yfx9 head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152) (Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yh5C {F}(head s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(Yh5B head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit Before Low O After(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma Yh5D {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N&Ix&LF&LH)Addr C E Before Low O After Init.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(Yh5C head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)Before Low O After(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End QbrU.
Module QbrV.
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
Import QiD QbYq QA1 Qup QbrU Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qaq QJ QkB QN Qat SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yh5E(head h x z:state 64 F)cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n log<=floor ->w2n log<=w2n arr+128 ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(Yh5B head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before Low Ord ltac:(lia) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End QbrV.
Module QbrW.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QiD QfZ Qbl5 Qbl6 QbiM Qbjh QbWw QEb QA1 Qdl QbZ Qbjp Qup QE5 Qh0 Qas QT QU Qan QaG Qah QaE Qf8 QQ Qba Qac Qai Qaq QJ Qab QY QN SiteTracker QG QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh5F input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>YoI o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->Yge o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(Ygsr o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws&item&items&Placed&Gap&Seed&Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old ws item items Placed Gap Seed Prefix)as(Rows&Cache).
destruct Key as[Sep|New].
- assert(Mode:Yet y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(Yp0 y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(Ygo y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
exact(Ygqc input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YlJ y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
refine(proj1(Ygqm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior& (rn&State) &Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QbrW.
Module QbrX.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf QiD Qju QbNn Qbl5 Qbl6 QbYq Qhe QbWw QbUr QA1 Qup QE5 Qh0 Qas QT QU Qan Qvo Qaa QaG Qah QaE Qf8 QQ Qbu Qac Qai Qaq QJ QaU Qab QY QN SiteTracker QG QdZ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh5G input ctxt s0 k sys head cell dir floor packet stop(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun x:S=>YoI o x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) -> (exists ws item items,Ycm o ws bs/\Ygsq o bs pl bo tx log msg fence items item/\ YbN o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\ YbV o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
intros(ws&item&items&Placed&Gap&Seed&Prefix)PL O BA Low SP Nib OriginHead Init.
assert(Mid:YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live ws item items Placed Gap Seed Prefix)as(Rows&Cache).
exact(proj1(YgIY input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first(n2w 0)address lo items target _ D M0 Sys At U P(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem Yh5H input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>YoI o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->Yge o bs pl rows n bo arr tx log buf address msg fence first lo ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yh5G input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run(Ygsr o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet ltac:(unfold YF;rewrite<-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))PL O BA Low SP Nib OriginHead(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End QbrX.
Module QbrY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaT Qae Qau Qaa QZ Qbk3 Qup QeR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qau.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qat.
Import Qul Qbi QeR Qau Qb9E.
Lemma Yh5I {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yr0 s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(Ygr8 s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a[I|[I|[I|(r&b&len&In&Peer&Seg&C)]]];apply K; [now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_&_&_&_&_&_&Fit&Top&_).
pose proof(w2n_lt hp).
intros i I;unfold Yl;apply K;right;right;left;unfold YD.
destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbrY.
Module QbrZ.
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
Import Qbl5 QbYV QbXb QblU QblS QbTI QbWw Qbhy QE5 Qas QZ QT Qa4 Qap QfB QaG QaE QeR QQ Qac QJ QN Qau QG Qaa QA1 Qb94 QbXd QnJ QdB Qwm QbrY Qup.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem Yh5J input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->YcG s ev rec ->Yl s ev 88=panSem.Word l ->YgPw s x ev ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Y3V s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\Yr0 x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO(Pair& (Warm&Fields) &Early).
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgNP x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,YgDc bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygti input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(Y1s input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia)_ Run).
refine(Ygtf s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet)ev E l data cap Slot Data Size SmallCap Heap)as(Above&_);left;lia. }
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh5I x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf1X x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+exact(YbU _ _(YbM(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros[].
*exact(YbU _ _(YbM(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbU _ _(YbM(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+split.
*apply(Ysb x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yic x t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply LK;right;left;unfold YD;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End QbrZ.
Module Qbra.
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
Import QiD Qbl5 QAC Qbl6 QbZQ QblR QbrZ QA1 QbYi QbWw QbiV Qdl QbZ QE5 Qh0 Qas QZ QT Qag Qcu Qan QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QY QN Qc5 SiteTracker QG.
Import Qup.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5K input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Yr0 x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(YBX x y z bs tx msg(YAX x y bs tx msg eq_refl)(proj2 result))) (Yh5J input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call PL BO(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(Ya0 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End Qbra.
Module Qbrb.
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
Import Qbl5 QbTI QbWw QI8 QE5 Qas Qmj QaG QaE QeR Qey QaJ QaR QN Qau Qae QZ Qaa QA1 Qb94 Qb5 QnJ QdB Qwm QQ QbrY Qup.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem Yh5L {F} head cell dir floor packet stop(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in YF s ev ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Step x ->Yn x cursor ->Yn t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) -> (forall base len,X base len ->YcF s ev base len/\w2n msg+176<=w2n base/\ exists owns,Y7 x bs tx msg fence first owns/\owns base len) -> (forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\Yr0 x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO(Pair& (Warm&Fields) &Early).
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)as(ws&item&L&Placed&Gap&Seed&Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yn in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,YgDc bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(YuH x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YD in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YD in J;lia].
destruct(YfHH x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_&Above&_);left;lia]. }
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yh5I x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(Yf1X x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+apply Keys;cbn;tauto.
+intros[];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+split.
*apply(Ysb x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yic x t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply LK;right;left;unfold YD;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Qbrb.
Module Qbrc.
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
Import QbYY QbZU Qbl3 Qbl5 QAC Qbl6 QbWw Qbrb QA1 QbZ QE5 QeS Qci QZ QT Qa4 QIv Qcu Qap QfB QaG QaE Qzp QQ Qkl Qac Qbr Qaq QJ Qey Qmi QN QjR SiteTracker Qc9 Qjf Qae Qak.
Import Qup.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yh5M {F} head cell dir floor packet stop(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>YoI s u bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Ycb s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\Yr0 x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(YIQ(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y2t y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine((fun result=>conj(proj1 result)(YBX x y t bs tx msg(YAX x y bs tx msg eq_refl)(proj2 result))) (Yh5L head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(YeY s ev)cursor top Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _ My PL BO(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "bal_accounts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "bal_idx_stor")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "bal_idx_accts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya0 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygsn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End Qbrc.
Module Qbrd.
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
Import QiD Qbrc QA1 QbZR Qbl5 QAC QbZQ QblR QbYi Qb8m QbWw QbiZ QbiV QbiX Qdl QbZ Qbid QE5 QqS Qh0 Qas QZ QT Qag Qcu Qan QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai Qaq QJ Qab QY Qnc QN Qc5 SiteTracker QG.
Import Qup.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yh5N input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Ysm msg tx s ->YgC s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Yr0 x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yji u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygte input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(YgoY input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yh5M head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call PL BO Gx).
Qed.
End Qbrd.
Module Qbre.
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
Import QaD QZ QT QU Qaa QiN QQ QcF Qs2 Qbh QaJ QN Qau Qat QaT QbE Qa0 QcU Qfu Qbm Qbi Qab Qrz QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh5O {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall base off, (base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160)) ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yo r) ->YaT s h r ->YaT t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h&os&fs&ws&_&_&_&_&_&_&_&_&BG&_&Bl&_).
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ os YaL Bl Mem)as(pre0&item0&post0&_& (Slot&_)).
destruct(Yp7 s t bs _ ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(Ycu s en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&Bs&Ts&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv en bs _ old YaL Block Mem)as(pre&item&post&Eo& ((_&Cell) &_)).
unfold Yl in Cell;rewrite(f_equal(@memory _ _)Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold Yl in Field;rewrite Field in Cell;injection Cell as Id.
unfold Ya in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready&Away).
pose proof(Ylk en fin hp item key(n2w 1)rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len a L Size End(proj1(YfV _ _)Away b len Own)C). }
split.
- unfold Yl;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep tx 72);[left;right;split;reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yfc s t floor r Tr D B).
assert(Bind:Yl en base off=Word(Yo r)).
{ unfold Yl;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
  assert(Side:exists spec items, (items=fresh \/items=warm) /\record_offset spec=off/\ exists specs,List.In spec specs/\List.Forall2(YaU en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp&items&Which&Off&specs&Member&Rows).
destruct(Ybv _ _ _ _ sp Rows Member)as(p&q&rest&E& ((_&Read) &_)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(Yba en floor hp r q(proj1(YiZ s en _ _ Entry Tr)) (proj1(proj1 Group q Iq))Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:Yo item<>Yo r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh++warm))(Yo item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L&_&St&Rep).
destruct(YcE en hp _ _ _ _ Rep L St b len Seg)as(Low&Size&End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len x Low Size End(proj1(YfV _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End Qbre.
Module Qbrf.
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
Import QaD QZ QT QU QJ2 Qaa QiN QQ Qm5 Qs2 Qbh QaJ QN Qau Qat Qb9j QaT QbE Qa0 QbrO QcU Qfu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma Yh5P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->forall base off,Y12 bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yo r) ->YaT s h r ->YaT t h r.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
destruct(Ybv _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YD b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yau(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ylk s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfV _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Ywu s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YD,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
intros base off P Apart;split.
- unfold Yl;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Owned bs 80);[left;left;left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yfc s t h r Tr D B).
pose proof(Yh4z s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:Yo item<>Yo r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YOZ _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yo(old++pre0))(map Yo rest0)(Yo item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q&_)|[(_&A)|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybv _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YOZ _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf3m s tx _ _ Tx(proj2(YOZ _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yo(old++pre0))(map Yo(rest0++warm))(Yo item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma Yh5Q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh4v s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(Yh5P s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros[->| ->];assumption.
Qed.
Lemma Yh5R {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->record_offset sp=64 ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yh4v s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(Yh5Q s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia)ltac:(lia)).
Qed.
End Qbrf.
Module Qbrg.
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
Import QZ QT QU QiN QQ QaJ QN Qat QaT Qae QbE Qa0 Qab QcU QbrO QbrP Qko QbrR Qbrf QeO QUw QRI Qnz QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh5S {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:let RM:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->Ypz origin s bs tx msg -> (RM t/\Ypz origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run(Reads&Pins).
assert(Post:RM t/\Y3C t tx/\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A&Hi&Fit)|Heap].
- destruct(YdaL s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt&At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(Ydb0 phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt&At).
split;[exact Rt|destruct phase].
+split;[|intro E;right;exact At]. destruct At as(h&r&H&S&Tr&W&_);exists h,r;auto.
+split;[exact At|discriminate]. }
destruct Post as(R&PostIndex&Repeat).
refine(conj(conj R _)Repeat).
pose proof R0 as(h0&os&fs&ws&H0&_&_&_&_&_&_&_&_&TG&_&Tx0&_).
destruct(Ybv s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)TG Slot K Run)as(en&fin&rv&Tab&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 8=Word(Yo item)).
{ change(Yl(Yj en)tx 8=Word(Yo item));rewrite Entry;exact(proj2 Slot). }
pose proof(Yh5P en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)_ rv(Ycu s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)Cell Me Tab(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,Y12 bs tx msg base off ->off<>8 ->Yl t base off=Yl s base off/\ forall h r,Yl s base off=Word(Yo r) ->YaT s h r ->YaT t h r).
{ intros base off Kind N.
destruct(Yh4y s en bs tx msg Entry base off Kind)as(E&A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B&C).
destruct(Yh4y fin t bs tx msg Exit base off Kind)as(D&F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,Y12 bs tx msg base off ->off<>8 ->Yl s base off=Word(Yo r) ->YaT s h r ->Yl t base off=Word(Yo r) /\YaT t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E&Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite<-E in Sl.
pose proof(Yh4z t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjZ s msg off ->YjZ t msg off).
{ intros off Km L stop Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Sl&Tr);exists r;exact(Move msg off h0 r(or_intror(or_intror(conj eq_refl Km)))ltac:(destruct Km;lia)Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y12;auto 7)ltac:(lia) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+exact PostIndex.
+destruct(Move bs 72 hb b ltac:(unfold Y12;auto 6)ltac:(lia) (proj2 Sb)Rb)as(S&T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End Qbrg.
Module Qbrh.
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
Import QZ QT QU QiN QQ QaJ QN Qat QaT Qae Qab QcU QbrO QbrP Qko Qbre Qbhv Q8D QbrR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh5T {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yhw s bs addr ->mapped s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros R0 R Ready M K Run(Reads&Pins).
pose proof(Yh5O s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(YgnL s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
pose proof R0 as(h0&_&_&_&H0&_).
destruct Reads as((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,((base=tx/\ (off=8 \/off=40)) \/ (base=msg/\ (off=152 \/off=160))) ->Yl s base off=Word(Yo r) ->YaT s h r ->Yl t base off=Word(Yo r) /\YaT t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh4z t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group(or_intror Kind)Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->YjZ s msg off ->YjZ t msg off).
{ intros off Km L stop Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(L h0 H0)as(r&Slot&Tr);exists r;exact(Move msg off h0 r(or_intror(conj eq_refl Km))Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc)Rc)as(S&T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa)Ra)as(S&T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qbrh.
Module Qbri.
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
Import QeO QaB QbYv Qc7 Qas Q1v Qgo QO5 Qkt Qab QT QU Qan Qah QS3 QQ QbF QtJ Qnz QbA4 Qac Qai QJ QY QaJ QQ6 QN QG Qbrg Qbrh QbrR QbrP QbNj QcF Q8D QgY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>Ypz origin x bs tx msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t/\Pin t.
Lemma Yh5U(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(Yi7 s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:Yhw mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp&_&_&_&H&Al&_).
destruct(YfwE mark bs key hp H Al(Yi7 s mark bs key Entry Phase))as(tab&Slot&h&r&Ph&Addr0&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Yba mark h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(Yh5T origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)Read(pinned_frame origin marked before bs tx msg Next Pz))as(_&End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.
Lemma Yh5V(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Yoe(Yh guestFn_get_account_optional)).
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yh5S origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A&PhaseU).
pose proof(proj1 A)as Ru.
pose proof(Y3F s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(pinned_frame origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yh5S origin mark marked bs pl rows n bo arr tx log builder msg fence first key false Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(pinned_frame origin u mark bs tx msg Entry(proj2 A)))as(C&_).
pose proof(Y3F mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(Yi7 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yh5U marked last key value AtBlock(proj1 C)BlockZ(YFZ mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.
Theorem Yh5W origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yh5V bs pl rows n bo arr tx log builder msg fence first origin(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y8n origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbri.
Module Qbrj.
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
Import Qbf Qbri QbrR QbrO QbZh QD8 QT QU Qan Qah QQ QbF QtJ Qnz QbA4 Qac Qai QJ QY Q4V QaJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem Yh5X origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Ypz origin en bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:Ytq en y bs tx msg fence first).
{ refine(YrE en x y bs tx msg fence first(Ywr en x _ _ _ _ _ eq_refl)_).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgTK input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp) (Yi7 en x bs key eq_refl Kb)eq_refl(YTt en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh5W origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp) (Yi7 en x bs key eq_refl Kb)eq_refl(YTt en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl) (pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with|- Ypz _ ?fin _ _ _=>exact(Y8n origin y fin bs pl rows n bo arr tx log builder msg fence first Ry(YTt y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte) (Yh4x y fin bs tx msg(f_equal fst Data)Dom Byte)Dom Py)end.
Qed.
End Qbrj.
Module Qbrk.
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
Import QaD QZ QT QU Qaa QiN QQ QcF Qs2 Qbh QN Qau Qat QaT Qae Qab QcU Qfu QbrO QbrP Qko Qa9 Qajr QpN QeR QbrR Qb9M Qbju.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yh5Y {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaT s hp r ->Y13 hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Gr&_&Bnd)IrG Tr RQ M T K V Run(((hc&c&_&Sc&Rc&Wc) & ((ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &Aa&Ak) &Pins).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=(old++fresh)++warm)in*.
destruct(Ygqt s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Rq:forall q,List.In q G ->forall segbase k,YV q segbase k ->88<=w2n segbase/\24<=k/\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->Yau(fun segbase k=>segbase=segb/\k=len)r ->YD segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(Ylk s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(YfV _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->YD segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->Yo q<>Yo r ->YV q segb len ->YD segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1&B2&B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite<-(Pins off I);unfold Yl;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold YD;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,Y12 bs tx msg base off ->Yl s base off=Word(Yo q) ->YaT s h q ->exists z,Yl t base off=Word(Yo z) /\YaT t stop z/\ Yo z=Yo q/\Yaw z=Yaw q).
{ intros base off h q Kind Slot Row.
assert(Cell:Yl t base off=Yl s base off).
{ unfold Yl;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold YD;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YD;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YD;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by lia;lia]. }
pose proof(Yh4z s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J&_)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(Yo q=Yo r))as[E|Ne].
- assert(q=r)by exact(Yba s h hp q r(proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(Y0U t hp stop q);[|exact(proj1 Span)].
apply(Yfc s t hp q(conj(proj1(proj1 Gr q Iq))(proj2 Row))Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,Y12 bs tx msg msg off ->YjZ s msg off ->YjZ t msg off).
{ intros off Kind L top Ptr;unfold Yn in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
destruct(L hp H)as(z&Slot&R);destruct(Move msg off hp z Kind Slot R)as(q&S&P&_);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold Y12;auto 6) (proj2 Sc)Rc)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+destruct(Move tx 8 ha a ltac:(unfold Y12;auto 6) (proj2 Sa)Ra)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+destruct(Move bs 72 hb b ltac:(unfold Y12;auto 6) (proj2 Sb)Rb)as(q&S&P&E&D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold Y12;auto 6|exact Aa].
- apply Link;[unfold Y12;auto 6|exact Ak].
Qed.
Lemma Yh5Z {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->YaT s hp r ->YpU(Yo r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yde(table_arrays_at r))(table_stride r)key(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypz origin s bs tx msg ->Ypz origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(Yh5Y origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret Lay Member Tr(or_intror Key)).
Qed.
End Qbrk.
